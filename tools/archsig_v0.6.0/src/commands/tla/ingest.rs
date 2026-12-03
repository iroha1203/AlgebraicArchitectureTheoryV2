//! `archsig tla ingest`: TLC 実行ログと対応表（`archsig.tla-mapping/1`）を解析し、
//! 有限モデル検査の原始観測事実と反例／境界超過／デッドロック最終状態を
//! 根拠付き（SHA-256・UTF-8 byte span・`runtime_observation`・対応範囲明示）で
//! `archsig.archmap/2` へ還流する。

use super::tlc_log::{TlcOutcomeKind, parse_tlc_log};
use super::{
    TLA_INGEST_FORMAT, TLA_MAPPING_FORMAT, check_control, encode_pretty_json, invalid_issue,
    is_valid_archmap_id, is_valid_qname, is_valid_tla_module_name, jnode_to_json,
    relative_slash_path, validate_output_file, write_output_file_atomic,
};
use crate::cli::{TlaIngestArgs, active_out_options, emit_progress};
use crate::commands::{CommandOutput, read_bounded};
use crate::run::Signals;
use archsig_common::canonical::{Json, JsonObject, sha256_digest};
use archsig_common::control::Control;
use archsig_common::issue::Code;
use archsig_common::json::{JNode, JValue};
use std::collections::{BTreeMap, BTreeSet};

struct MappingVar {
    archsig_field: String,
    tla_var: String,
    ty: String,
}

struct ParsedMapping {
    module: String,
    subject: String,
    entity: String,
    source_origin_mode: String,
    correspondence_kind: String,
    bounded_variable_count: u64,
    variables: Vec<MappingVar>,
    inv_to_law: BTreeMap<String, String>,
    assumptions: Vec<String>,
}

pub fn execute(
    args: &TlaIngestArgs,
    max_file_bytes: u64,
    signals: &mut dyn Signals,
    control: &Control,
) -> Result<CommandOutput, crate::run::Outcome> {
    let out_opts = active_out_options();
    validate_output_file(&args.out, out_opts, signals)?;
    check_control(control, signals)?;

    emit_progress("tla ingest: reading mapping, TLC log, and base ArchMap");
    let mapping_bytes = read_bounded(&args.mapping, max_file_bytes, signals)?;
    check_control(control, signals)?;
    let log_bytes = read_bounded(&args.tlc_log, max_file_bytes, signals)?;
    check_control(control, signals)?;
    let map_bytes = read_bounded(&args.archmap, max_file_bytes, signals)?;
    check_control(control, signals)?;

    let mapping_jnode = archsig_common::json::parse_with_max_depth(
        &mapping_bytes,
        archsig_common::limits::DEFAULT_MAX_JSON_DEPTH,
    )
    .map_err(|iss| invalid_issue(signals, iss.code, iss.message))?;
    let mapping = parse_mapping(&mapping_jnode)
        .map_err(|(code, msg)| invalid_issue(signals, code, msg))?;

    let log_text = std::str::from_utf8(&log_bytes).map_err(|err| {
        invalid_issue(
            signals,
            Code::Syntax,
            format!("TLC log must be valid UTF-8: {err}"),
        )
    })?;
    let expected_invariants: BTreeSet<String> = mapping.inv_to_law.keys().cloned().collect();
    let parsed_log = parse_tlc_log(
        log_text,
        &mapping.module,
        &mapping.correspondence_kind,
        &expected_invariants,
    )
    .map_err(|msg| invalid_issue(signals, Code::Syntax, msg))?;

    check_control(control, signals)?;

    let base_map_jnode = archsig_common::json::parse_with_max_depth(
        &map_bytes,
        archsig_common::limits::DEFAULT_MAX_JSON_DEPTH,
    )
    .map_err(|iss| invalid_issue(signals, iss.code, iss.message))?;
    // 仕様（execution.md §7）に従い、未知版の null や新欄を schema/JSON 変換エラーにせず
    // format / semantics を先に判定する。
    validate_jnode_header(&base_map_jnode, "archsig.archmap/2", "base ArchMap")
        .map_err(|(code, msg)| invalid_issue(signals, code, msg))?;
    let mut base_json =
        jnode_to_json(&base_map_jnode).map_err(|msg| invalid_issue(signals, Code::Syntax, msg))?;
    let Json::Obj(ref mut root_obj) = base_json else {
        return Err(invalid_issue(
            signals,
            Code::Syntax,
            "base ArchMap root must be a JSON object",
        ));
    };

    let root_ref = args.root.as_deref();
    let log_rel_path = relative_slash_path(&args.tlc_log, root_ref)
        .map_err(|msg| invalid_issue(signals, Code::Syntax, msg))?;
    let map_rel_path = relative_slash_path(&args.mapping, root_ref)
        .map_err(|msg| invalid_issue(signals, Code::Syntax, msg))?;

    let log_digest = sha256_digest(&log_bytes);
    let mapping_digest = sha256_digest(&mapping_bytes);

    let snap_id = args
        .snapshot_id
        .clone()
        .unwrap_or_else(|| format!("tla_{}", sanitize_id(&mapping.module)));
    if !is_valid_archmap_id(&snap_id) {
        return Err(invalid_issue(
            signals,
            Code::Syntax,
            format!("invalid snapshot id `{snap_id}`: must match [A-Za-z][A-Za-z0-9_.-]*"),
        ));
    }
    if let Some(rec_ent) = &args.record_entity
        && !is_valid_qname(rec_ent)
    {
        return Err(invalid_issue(
            signals,
            Code::Syntax,
            format!(
                "invalid --record-entity QName `{rec_ent}`: expected Module.Entity"
            ),
        ));
    }
    if let Some(rec_sub) = &args.record_subject
        && !is_valid_archmap_id(rec_sub)
    {
        return Err(invalid_issue(
            signals,
            Code::Syntax,
            format!(
                "invalid --record-subject id `{rec_sub}`: must match [A-Za-z][A-Za-z0-9_.-]*"
            ),
        ));
    }

    let id_tag = sanitize_id(&snap_id);
    let src_log_id = format!("src_tlc_log_{id_tag}");
    let src_map_id = format!("src_tla_map_{id_tag}");
    let orig_verdict_id = format!("o_tlc_verdict_{id_tag}");
    let orig_trace_id = format!("o_tlc_trace_{id_tag}");

    let violated_law = match &parsed_log.outcome {
        TlcOutcomeKind::InvariantViolated(inv) => mapping.inv_to_law.get(inv).cloned(),
        _ => None,
    };

    let effective_correspondence = match &parsed_log.outcome {
        TlcOutcomeKind::BoundedPass => "finite_model_bounded",
        TlcOutcomeKind::ExactFinitePass => "exact_finite_domain",
        TlcOutcomeKind::InvariantViolated(_) => "counterexample_refutation",
        TlcOutcomeKind::BoundExceeded => "bound_exceeded",
        TlcOutcomeKind::Deadlock => "deadlock_counterexample",
    };

    // TLC モデル検査結果は実装コード観測（observed）へ付け替えない（inputs.md §§2, 6）
    let ingested_origin_mode = if mapping.source_origin_mode == "specification" {
        "specification"
    } else {
        "proposed"
    };
    let verdict_str = parsed_log.outcome.verdict_str();

    // sources[] へ tlc.log と tla-mapping.json を追記
    let sources_arr = get_mut_array(root_obj, "sources")
        .map_err(|msg| invalid_issue(signals, Code::Syntax, msg))?;
    push_unique_by_id(
        sources_arr,
        &src_log_id,
        Json::obj([
            ("id", Json::str(&src_log_id)),
            ("uri", Json::str(format!("file://{log_rel_path}"))),
            ("revision", Json::str(format!("tlc-{}", mapping.module))),
            ("digest", Json::str(&log_digest)),
        ]),
    )
    .map_err(|msg| invalid_issue(signals, Code::DuplicateFact, msg))?;
    push_unique_by_id(
        sources_arr,
        &src_map_id,
        Json::obj([
            ("id", Json::str(&src_map_id)),
            ("uri", Json::str(format!("file://{map_rel_path}"))),
            ("revision", Json::str(format!("tlc-{}", mapping.module))),
            ("digest", Json::str(&mapping_digest)),
        ]),
    )
    .map_err(|msg| invalid_issue(signals, Code::DuplicateFact, msg))?;

    // origins[] へ runtime_observation 由来を追記（対応種別・有限境界数・仮定を note へ明記）
    let note = format!(
        "correspondence={effective_correspondence}; verdict={verdict_str}; bounded_vars={}; assumptions=[{}]",
        mapping.bounded_variable_count,
        mapping.assumptions.join(", ")
    );
    let origins_arr = get_mut_array(root_obj, "origins")
        .map_err(|msg| invalid_issue(signals, Code::Syntax, msg))?;
    push_unique_by_id(
        origins_arr,
        &orig_verdict_id,
        Json::obj([
            ("id", Json::str(&orig_verdict_id)),
            ("mode", Json::str(ingested_origin_mode)),
            (
                "method",
                Json::str(format!(
                    "TLC model check log ingestion ({}; {})",
                    mapping.module, effective_correspondence
                )),
            ),
            ("kind", Json::str("runtime_observation")),
            (
                "locations",
                Json::Arr(vec![
                    Json::obj([
                        ("source", Json::str(&src_log_id)),
                        ("path", Json::str(&log_rel_path)),
                        (
                            "span",
                            Json::Arr(vec![
                                Json::Nat(parsed_log.verdict_span.0 as u64),
                                Json::Nat(parsed_log.verdict_span.1 as u64),
                            ]),
                        ),
                    ]),
                    Json::obj([
                        ("source", Json::str(&src_map_id)),
                        ("path", Json::str(&map_rel_path)),
                    ]),
                ]),
            ),
            ("note", Json::str(&note)),
        ]),
    )
    .map_err(|msg| invalid_issue(signals, Code::DuplicateFact, msg))?;

    let mut subjects_json: Vec<Json> = Vec::new();
    let mut atoms_json: Vec<Json> = Vec::new();
    let mut ce_subject_id: Option<String> = None;

    // 反例・TypeOK 境界超過・デッドロック時は最終状態の生値を元の ArchSig entity へ写して還流する
    if parsed_log.outcome.has_trace_state() {
        let trace_span = parsed_log
            .final_state_span
            .unwrap_or(parsed_log.verdict_span);
        let trace_label = match &parsed_log.outcome {
            TlcOutcomeKind::InvariantViolated(_) => "counterexample",
            TlcOutcomeKind::BoundExceeded => "TypeOK bound-exceeded",
            TlcOutcomeKind::Deadlock => "deadlock",
            _ => unreachable!(),
        };
        push_unique_by_id(
            origins_arr,
            &orig_trace_id,
            Json::obj([
                ("id", Json::str(&orig_trace_id)),
                ("mode", Json::str(ingested_origin_mode)),
                (
                    "method",
                    Json::str(format!(
                        "TLC {trace_label} final state #{} ({})",
                        parsed_log.counterexample_length, mapping.module
                    )),
                ),
                ("kind", Json::str("runtime_observation")),
                (
                    "locations",
                    Json::Arr(vec![Json::obj([
                        ("source", Json::str(&src_log_id)),
                        ("path", Json::str(&log_rel_path)),
                        (
                            "span",
                            Json::Arr(vec![
                                Json::Nat(trace_span.0 as u64),
                                Json::Nat(trace_span.1 as u64),
                            ]),
                        ),
                    ])]),
                ),
                ("note", Json::str(&note)),
            ]),
        )
        .map_err(|msg| invalid_issue(signals, Code::DuplicateFact, msg))?;

        let sub_id = format!("{}_ce", mapping.subject);
        if !is_valid_archmap_id(&sub_id) {
            return Err(invalid_issue(
                signals,
                Code::Syntax,
                format!("derived trace subject id `{sub_id}` is not a valid ArchMap id"),
            ));
        }
        ce_subject_id = Some(sub_id.clone());
        subjects_json.push(Json::obj([
            ("id", Json::str(&sub_id)),
            ("type", Json::str(&mapping.entity)),
            ("origin", Json::str(&orig_trace_id)),
        ]));

        for mv in &mapping.variables {
            let raw_val = parsed_log.final_state.get(&mv.tla_var).ok_or_else(|| {
                invalid_issue(
                    signals,
                    Code::Syntax,
                    format!(
                        "TLC trace final state is missing mapped variable `{}` (`{}`)",
                        mv.tla_var, mv.archsig_field
                    ),
                )
            })?;
            let atom_val = parse_tla_value_to_archmap(&mv.ty, raw_val).map_err(|msg| {
                invalid_issue(
                    signals,
                    Code::Type,
                    format!(
                        "cannot map TLC value `{raw_val}` for `{}`: {msg}",
                        mv.archsig_field
                    ),
                )
            })?;
            atoms_json.push(Json::obj([
                (
                    "id",
                    Json::str(format!("a_ce_{}", sanitize_id(&mv.tla_var))),
                ),
                ("subject", Json::str(&sub_id)),
                ("field", Json::str(&mv.archsig_field)),
                ("value", atom_val),
                ("origin", Json::str(&orig_trace_id)),
            ]));
        }
    }

    // 任意の有限モデル検査・原始観測統計 entity（結論・人為フラグを注入せず TLC 実行事実のみを記録）
    let mut record_subject_id: Option<String> = None;
    if let Some(rec_ent) = &args.record_entity {
        let rec_sub_id = args
            .record_subject
            .clone()
            .unwrap_or_else(|| format!("rec_{id_tag}"));
        if ce_subject_id.as_deref() == Some(rec_sub_id.as_str()) {
            return Err(invalid_issue(
                signals,
                Code::DuplicateFact,
                format!(
                    "--record-subject `{rec_sub_id}` collides with trace subject id `{rec_sub_id}`"
                ),
            ));
        }
        record_subject_id = Some(rec_sub_id.clone());
        subjects_json.push(Json::obj([
            ("id", Json::str(&rec_sub_id)),
            ("type", Json::str(rec_ent)),
            ("origin", Json::str(&orig_verdict_id)),
        ]));
        let rec_atoms: [(&str, Json); 7] = [
            (
                "states_generated",
                Json::str(parsed_log.states_generated.to_string()),
            ),
            (
                "distinct_states",
                Json::str(parsed_log.distinct_states.to_string()),
            ),
            ("depth", Json::str(parsed_log.depth.to_string())),
            (
                "counterexample_length",
                Json::str(parsed_log.counterexample_length.to_string()),
            ),
            ("deadlock_found", Json::Bool(parsed_log.deadlock)),
            ("type_ok_violated", Json::Bool(parsed_log.type_ok_violated)),
            (
                "bounded_variable_count",
                Json::str(mapping.bounded_variable_count.to_string()),
            ),
        ];
        for (fname, fval) in rec_atoms {
            atoms_json.push(Json::obj([
                ("id", Json::str(format!("a_rec_{fname}"))),
                ("subject", Json::str(&rec_sub_id)),
                ("field", Json::str(format!("{rec_ent}.{fname}"))),
                ("value", fval),
                ("origin", Json::str(&orig_verdict_id)),
            ]));
        }
    }

    // snapshots[] へ新規 snapshot を追記
    let snapshots_arr = get_mut_array(root_obj, "snapshots")
        .map_err(|msg| invalid_issue(signals, Code::Syntax, msg))?;
    push_unique_by_id(
        snapshots_arr,
        &snap_id,
        Json::obj([
            ("id", Json::str(&snap_id)),
            ("origin", Json::str(&orig_verdict_id)),
            ("subjects", Json::Arr(subjects_json)),
            ("atoms", Json::Arr(atoms_json)),
        ]),
    )
    .map_err(|msg| invalid_issue(signals, Code::DuplicateFact, msg))?;

    let out_bytes = encode_pretty_json(&base_json, &args.out, signals)?;
    check_control(control, signals)?;
    write_output_file_atomic(&args.out, out_bytes.as_bytes(), out_opts, signals)?;

    let mut summary_obj = JsonObject::from([
        ("format".into(), Json::str(TLA_INGEST_FORMAT)),
        ("semantics".into(), Json::str(archsig_input::law::SEMANTICS)),
        ("module".into(), Json::str(&mapping.module)),
        ("verdict".into(), Json::str(verdict_str)),
        (
            "correspondence_kind".into(),
            Json::str(effective_correspondence),
        ),
        (
            "ingested_origin_mode".into(),
            Json::str(ingested_origin_mode),
        ),
        (
            "bounded_variable_count".into(),
            Json::Nat(mapping.bounded_variable_count),
        ),
        (
            "states_generated".into(),
            Json::Nat(parsed_log.states_generated),
        ),
        (
            "distinct_states".into(),
            Json::Nat(parsed_log.distinct_states),
        ),
        ("depth".into(), Json::Nat(parsed_log.depth)),
        (
            "counterexample_length".into(),
            Json::Nat(parsed_log.counterexample_length),
        ),
        ("deadlock".into(), Json::Bool(parsed_log.deadlock)),
        (
            "type_ok_violated".into(),
            Json::Bool(parsed_log.type_ok_violated),
        ),
        ("snapshot_id".into(), Json::str(&snap_id)),
        (
            "output_archmap".into(),
            Json::str(args.out.to_string_lossy().into_owned()),
        ),
        (
            "assumptions".into(),
            Json::Arr(mapping.assumptions.iter().map(Json::str).collect()),
        ),
    ]);
    if let Some(inv) = &parsed_log.violated_invariant {
        summary_obj.insert("violated_invariant".into(), Json::str(inv));
    }
    if let Some(law_name) = &violated_law {
        summary_obj.insert("violated_law".into(), Json::str(law_name));
    }
    if let Some(sub) = ce_subject_id {
        summary_obj.insert("counterexample_subject".into(), Json::str(sub));
    }
    if let Some(rec) = record_subject_id {
        summary_obj.insert("record_subject".into(), Json::str(rec));
    }

    Ok(CommandOutput {
        json: Json::Obj(summary_obj),
        exit_code: 0,
    })
}

fn validate_jnode_header(
    node: &JNode,
    expected_format: &str,
    label: &str,
) -> Result<(), (Code, String)> {
    let JValue::Obj(entries) = &node.value else {
        return Err((Code::Syntax, format!("{label} root must be a JSON object")));
    };
    let format = match entries.iter().find(|(k, _)| k == "format") {
        Some((_, JNode { value: JValue::Str(s), .. })) => s.as_str(),
        _ => return Err((Code::Syntax, format!("{label} missing string field `format`"))),
    };
    if format != expected_format {
        return Err((
            Code::UnsupportedVersion,
            format!("unsupported {label} format `{format}` (expected `{expected_format}`)"),
        ));
    }
    match entries.iter().find(|(k, _)| k == "semantics") {
        Some((_, JNode { value: JValue::Str(s), .. })) if s == archsig_input::law::SEMANTICS => {
            Ok(())
        }
        Some((_, JNode { value: JValue::Str(other), .. })) => Err((
            Code::UnsupportedVersion,
            format!(
                "unsupported {label} semantics `{other}` (expected `{}`)",
                archsig_input::law::SEMANTICS
            ),
        )),
        None => Err((
            Code::UnsupportedVersion,
            format!(
                "unsupported {label} version: missing `semantics` (expected `{}`)",
                archsig_input::law::SEMANTICS
            ),
        )),
        Some(_) => Err((
            Code::Syntax,
            format!("{label} field `semantics` must be a string"),
        )),
    }
}

fn parse_mapping(node: &JNode) -> Result<ParsedMapping, (Code, String)> {
    validate_jnode_header(node, TLA_MAPPING_FORMAT, "tla-mapping")?;
    parse_mapping_body(node).map_err(|msg| (Code::Syntax, msg))
}

fn parse_mapping_body(node: &JNode) -> Result<ParsedMapping, String> {
    let _ = jnode_to_json(node)?;
    let JValue::Obj(entries) = &node.value else {
        return Err("tla-mapping root must be a JSON object".to_owned());
    };
    const ALLOWED_KEYS: &[&str] = &[
        "format", "semantics", "module", "reading", "snapshot", "subject", "entity",
        "source_origin_mode", "correspondence_kind", "bounded_variable_count", "check_deadlock",
        "digests", "variables", "actions", "invariants", "excluded_optional_laws", "assumptions",
    ];
    for (k, _) in entries {
        if !ALLOWED_KEYS.contains(&k.as_str()) {
            return Err(format!("unknown field `{k}` in tla-mapping"));
        }
    }
    let get_str = |key: &str| -> Result<String, String> {
        entries
            .iter()
            .find(|(k, _)| k == key)
            .and_then(|(_, v)| match &v.value {
                JValue::Str(s) if !s.is_empty() => Some(s.clone()),
                _ => None,
            })
            .ok_or_else(|| format!("tla-mapping missing nonempty string field `{key}`"))
    };
    let module = get_str("module")?;
    if !is_valid_tla_module_name(&module) {
        return Err(format!("invalid tla-mapping module name `{module}`"));
    }
    let _reading = get_str("reading")?;
    let snapshot = get_str("snapshot")?;
    if !is_valid_archmap_id(&snapshot) {
        return Err(format!("invalid tla-mapping snapshot id `{snapshot}`"));
    }
    let subject = get_str("subject")?;
    if !is_valid_archmap_id(&subject) {
        return Err(format!("invalid tla-mapping subject id `{subject}`"));
    }
    let entity = get_str("entity")?;
    if !is_valid_qname(&entity) {
        return Err(format!("invalid tla-mapping entity QName `{entity}`"));
    }
    let correspondence_kind = get_str("correspondence_kind")?;
    if !matches!(
        correspondence_kind.as_str(),
        "finite_model_bounded" | "exact_finite_domain"
    ) {
        return Err(format!(
            "invalid tla-mapping correspondence_kind `{correspondence_kind}` (expected `finite_model_bounded` or `exact_finite_domain`)"
        ));
    }
    let source_origin_mode = get_str("source_origin_mode")?;
    if !matches!(
        source_origin_mode.as_str(),
        "observed" | "proposed" | "specification"
    ) {
        return Err(
            "invalid tla-mapping `source_origin_mode` (expected `observed`, `proposed`, or `specification`)"
                .to_owned(),
        );
    }
    if !entries
        .iter()
        .any(|(k, v)| k == "check_deadlock" && matches!(v.value, JValue::Bool(_)))
    {
        return Err("tla-mapping missing boolean field `check_deadlock`".to_owned());
    }

    // digests オブジェクトの存在と sha256:<64桁小文字hex> 形式を確認
    let Some((_, JNode { value: JValue::Obj(digest_entries), .. })) =
        entries.iter().find(|(k, _)| k == "digests")
    else {
        return Err("tla-mapping missing `digests` object".to_owned());
    };
    const REQ_DIGESTS: &[&str] = &[
        "law_model_digest", "archmap_model_digest", "tla_bytes_digest", "cfg_bytes_digest",
    ];
    for (k, _) in digest_entries {
        if !REQ_DIGESTS.contains(&k.as_str()) {
            return Err(format!("unknown field `{k}` in tla-mapping digests"));
        }
    }
    for req_d in REQ_DIGESTS {
        let ok = digest_entries.iter().any(|(k, v)| {
            k == req_d
                && matches!(&v.value, JValue::Str(s) if s.len() == 71
                    && s.starts_with("sha256:")
                    && s.as_bytes()[7..].iter().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')))
        });
        if !ok {
            return Err(format!(
                "tla-mapping digests missing valid 64-hex sha256 field `{req_d}`"
            ));
        }
    }

    let mut variables = Vec::new();
    let mut seen_fields = BTreeSet::new();
    let mut seen_tla_vars = BTreeSet::new();
    let mut bounded_state_vars: u64 = 0;
    if let Some((
        _,
        JNode {
            value: JValue::Arr(arr),
            ..
        },
    )) = entries.iter().find(|(k, _)| k == "variables")
    {
        if arr.is_empty() {
            return Err("tla-mapping `variables` array must not be empty".to_owned());
        }
        for item in arr {
            let JValue::Obj(flds) = &item.value else {
                return Err("tla-mapping variables[] element must be an object".to_owned());
            };
            let f = |k: &str| -> Result<String, String> {
                flds.iter()
                    .find(|(fk, _)| fk == k)
                    .and_then(|(_, v)| match &v.value {
                        JValue::Str(s) if !s.is_empty() => Some(s.clone()),
                        _ => None,
                    })
                    .ok_or_else(|| format!("tla-mapping variables[] missing nonempty string `{k}`"))
            };
            let archsig_field = f("archsig_field")?;
            if !is_valid_qname(&archsig_field) {
                return Err(format!(
                    "invalid tla-mapping variables[].archsig_field `{archsig_field}`"
                ));
            }
            if !seen_fields.insert(archsig_field.clone()) {
                return Err(format!(
                    "duplicate archsig_field `{archsig_field}` in tla-mapping variables[]"
                ));
            }
            let tla_var = f("tla_var")?;
            if !tla_var.bytes().next().is_some_and(|b| b.is_ascii_alphabetic())
                || !tla_var.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return Err(format!(
                    "invalid tla-mapping variables[].tla_var `{tla_var}`"
                ));
            }
            if !seen_tla_vars.insert(tla_var.clone()) {
                return Err(format!(
                    "duplicate tla_var `{tla_var}` in tla-mapping variables[]"
                ));
            }
            let ty = f("type")?;
            let bound_node = flds.iter().find(|(fk, _)| fk == "bound").map(|(_, v)| v);
            match ty.as_str() {
                "Z" => {
                    let Some(bn) = bound_node else {
                        return Err(format!(
                            "tla-mapping Z variable `{archsig_field}` must include explicit `bound`"
                        ));
                    };
                    validate_mapping_bound(bn, &archsig_field)?;
                    bounded_state_vars += 1;
                }
                "Bool" => {
                    if bound_node.is_some() {
                        return Err(format!(
                            "tla-mapping Bool variable `{archsig_field}` must not specify `bound`"
                        ));
                    }
                }
                other => {
                    return Err(format!(
                        "unsupported tla-mapping variable type `{other}` on `{archsig_field}` (expected `Z` or `Bool`)"
                    ));
                }
            }
            variables.push(MappingVar {
                archsig_field,
                tla_var,
                ty,
            });
        }
    } else {
        return Err("tla-mapping missing `variables` array".to_owned());
    }

    let Some((_, JNode { value: JValue::Arr(act_arr), .. })) =
        entries.iter().find(|(k, _)| k == "actions")
    else {
        return Err("tla-mapping missing `actions` array".to_owned());
    };
    for item in act_arr {
        let JValue::Obj(flds) = &item.value else {
            return Err("tla-mapping actions[] element must be an object".to_owned());
        };
        for req_k in ["archsig_change", "short_name", "tla_action"] {
            if !flds
                .iter()
                .any(|(k, v)| k == req_k && matches!(&v.value, JValue::Str(s) if !s.is_empty()))
            {
                return Err(format!(
                    "tla-mapping actions[] missing nonempty string `{req_k}`"
                ));
            }
        }
    }

    let Some((_, JNode { value: JValue::Arr(excl_arr), .. })) =
        entries.iter().find(|(k, _)| k == "excluded_optional_laws")
    else {
        return Err("tla-mapping missing `excluded_optional_laws` array".to_owned());
    };
    if excl_arr.iter().any(|item| !matches!(item.value, JValue::Str(_))) {
        return Err("tla-mapping excluded_optional_laws[] element must be a string".to_owned());
    }

    let mut inv_to_law = BTreeMap::new();
    let Some((
        _,
        JNode {
            value: JValue::Arr(inv_arr),
            ..
        },
    )) = entries.iter().find(|(k, _)| k == "invariants")
    else {
        return Err("tla-mapping missing `invariants` array".to_owned());
    };
    for item in inv_arr {
        let JValue::Obj(flds) = &item.value else {
            return Err("tla-mapping invariants[] element must be an object".to_owned());
        };
        let inv = flds
            .iter()
            .find(|(k, _)| k == "tla_invariant")
            .and_then(|(_, v)| match &v.value {
                JValue::Str(s) if !s.is_empty() => Some(s.clone()),
                _ => None,
            })
            .ok_or_else(|| "tla-mapping invariants[] missing nonempty string `tla_invariant`".to_owned())?;
        let law = flds
            .iter()
            .find(|(k, _)| k == "archsig_law")
            .and_then(|(_, v)| match &v.value {
                JValue::Str(s) if !s.is_empty() => Some(s.clone()),
                _ => None,
            })
            .ok_or_else(|| "tla-mapping invariants[] missing nonempty string `archsig_law`".to_owned())?;
        if inv_to_law.insert(inv.clone(), law).is_some() {
            return Err(format!(
                "duplicate tla_invariant `{inv}` in tla-mapping invariants[]"
            ));
        }
    }

    let mut assumptions = Vec::new();
    let mut bounded_param_vars: u64 = 0;
    let Some((
        _,
        JNode {
            value: JValue::Arr(assump_arr),
            ..
        },
    )) = entries.iter().find(|(k, _)| k == "assumptions")
    else {
        return Err("tla-mapping missing `assumptions` array".to_owned());
    };
    for item in assump_arr {
        let JValue::Str(s) = &item.value else {
            return Err("tla-mapping assumptions[] element must be a string".to_owned());
        };
        if s.starts_with("param_domain:") {
            bounded_param_vars += 1;
        }
        assumptions.push(s.clone());
    }

    let expected_bounded = bounded_state_vars + bounded_param_vars;
    let bounded_variable_count = match entries.iter().find(|(k, _)| k == "bounded_variable_count") {
        Some((_, JNode { value: JValue::Num(raw), .. })) => {
            let declared = raw
                .parse::<u64>()
                .map_err(|_| format!("invalid tla-mapping `bounded_variable_count` `{raw}`"))?;
            if declared != expected_bounded {
                return Err(format!(
                    "inconsistent tla-mapping: bounded_variable_count ({declared}) does not match declared bounds ({expected_bounded})"
                ));
            }
            declared
        }
        Some(_) => {
            return Err("invalid tla-mapping `bounded_variable_count` (expected integer)".to_owned());
        }
        None => {
            return Err("tla-mapping missing integer field `bounded_variable_count`".to_owned());
        }
    };

    if correspondence_kind == "exact_finite_domain" && bounded_variable_count > 0 {
        return Err(format!(
            "inconsistent tla-mapping: correspondence_kind is `exact_finite_domain` but bounded_variable_count is {bounded_variable_count}"
        ));
    }
    if correspondence_kind == "finite_model_bounded" && bounded_variable_count == 0 {
        return Err(
            "inconsistent tla-mapping: correspondence_kind is `finite_model_bounded` but bounded_variable_count is 0"
                .to_owned(),
        );
    }

    Ok(ParsedMapping {
        module,
        subject,
        entity,
        source_origin_mode,
        correspondence_kind,
        bounded_variable_count,
        variables,
        inv_to_law,
        assumptions,
    })
}

fn validate_mapping_bound(node: &JNode, field: &str) -> Result<(), String> {
    let JValue::Obj(entries) = &node.value else {
        return Err(format!("tla-mapping bound on `{field}` must be an object"));
    };
    let get_int = |k: &str| -> Result<i128, String> {
        let raw = entries
            .iter()
            .find(|(ek, _)| ek == k)
            .and_then(|(_, v)| match &v.value {
                JValue::Str(s) => Some(s.as_str()),
                _ => None,
            })
            .ok_or_else(|| format!("tla-mapping bound on `{field}` missing string `{k}`"))?;
        raw.parse::<i128>()
            .map_err(|_| format!("tla-mapping bound `{k}` on `{field}` is not an integer: `{raw}`"))
    };
    let min = get_int("min")?;
    let max = get_int("max")?;
    if min > max {
        return Err(format!(
            "tla-mapping bound on `{field}` has min ({min}) > max ({max})"
        ));
    }
    Ok(())
}

fn parse_tla_value_to_archmap(ty: &str, raw: &str) -> Result<Json, String> {
    match ty {
        "Bool" => match raw {
            "TRUE" => Ok(Json::Bool(true)),
            "FALSE" => Ok(Json::Bool(false)),
            _ => Err(format!("expected TRUE or FALSE, got `{raw}`")),
        },
        "Z" => {
            let trimmed = raw.trim();
            let parsed: i128 = trimmed
                .parse()
                .map_err(|_| format!("expected integer literal, got `{raw}`"))?;
            Ok(Json::str(parsed.to_string()))
        }
        other => Err(format!("unsupported mapped type `{other}`")),
    }
}

fn get_mut_array<'a>(obj: &'a mut JsonObject, key: &str) -> Result<&'a mut Vec<Json>, String> {
    match obj.get_mut(key) {
        Some(Json::Arr(arr)) => Ok(arr),
        _ => Err(format!("base ArchMap missing `{key}` array")),
    }
}

fn push_unique_by_id(arr: &mut Vec<Json>, id: &str, entry: Json) -> Result<(), String> {
    let dup = arr.iter().any(
        |item| matches!(item, Json::Obj(o) if matches!(o.get("id"), Some(Json::Str(s)) if s == id)),
    );
    if dup {
        return Err(format!(
            "duplicate id `{id}` already present in base ArchMap"
        ));
    }
    arr.push(entry);
    Ok(())
}

fn sanitize_id(raw: &str) -> String {
    let mut out: String = raw
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if out.is_empty() || !out.bytes().next().is_some_and(|b| b.is_ascii_alphabetic()) {
        out.insert_str(0, "tla_");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_mapping_rejects_invalid_correspondence_kind_and_inconsistent_bounds() {
        let h64 = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let base_ok = format!(
            r#"{{"format":"archsig.tla-mapping/1","semantics":"archsig/0.6.0","module":"Demo","reading":"R","snapshot":"snap1","subject":"s1","entity":"M.E","source_origin_mode":"proposed","correspondence_kind":"exact_finite_domain","bounded_variable_count":0,"check_deadlock":true,"digests":{{"law_model_digest":"sha256:{h64}","archmap_model_digest":"sha256:{h64}","tla_bytes_digest":"sha256:{h64}","cfg_bytes_digest":"sha256:{h64}"}},"variables":[{{"archsig_field":"M.E.b","tla_var":"b","type":"Bool"}}],"actions":[],"invariants":[],"excluded_optional_laws":[],"assumptions":[]}}"#
        );
        let ok_node = archsig_common::json::parse_with_max_depth(base_ok.as_bytes(), 32).unwrap();
        assert!(parse_mapping(&ok_node).is_ok());

        for (case, needle) in [
            (base_ok.replace("exact_finite_domain", "universal_proof"), "correspondence_kind"),
            (base_ok.replace(r#""source_origin_mode":"proposed","#, ""), "source_origin_mode"),
            (base_ok.replace(r#""bounded_variable_count":0,"#, ""), "bounded_variable_count"),
            (base_ok.replace(h64, "aaa"), "64-hex sha256"),
            (base_ok.replace(r#""assumptions":[]"#, r#""assumptions":[],"extra":1"#), "unknown field"),
            (base_ok.replace(r#""actions":[]"#, r#""actions":[null]"#), "null"),
            (
                base_ok.replace(
                    r#"{"archsig_field":"M.E.b","tla_var":"b","type":"Bool"}"#,
                    r#"{"archsig_field":"M.E.x","tla_var":"x","type":"Z","bound":{"min":"0","max":"2"}}"#,
                ),
                "does not match declared bounds",
            ),
            (
                base_ok.replace(
                    r#"{"archsig_field":"M.E.b","tla_var":"b","type":"Bool"}"#,
                    r#"{"archsig_field":"M.E.x","tla_var":"x","type":"Z"}"#,
                ),
                "bound",
            ),
        ] {
            let n = archsig_common::json::parse_with_max_depth(case.as_bytes(), 32).unwrap();
            let (code, err) = parse_mapping(&n).err().expect("must reject invalid mapping");
            assert_eq!(code, Code::Syntax, "case `{needle}` got {err}");
            assert!(err.contains(needle), "expected `{needle}` in `{err}`");
        }

        let unsup = r#"{"format":"archsig.tla-mapping/2","semantics":"archsig/0.6.0","future":null}"#;
        let n4 = archsig_common::json::parse_with_max_depth(unsup.as_bytes(), 32).unwrap();
        assert_eq!(parse_mapping(&n4).err().unwrap().0, Code::UnsupportedVersion);
    }

    #[test]
    fn validate_jnode_header_checks_version_before_schema_and_nulls() {
        let parse = |s: &[u8]| archsig_common::json::parse_with_max_depth(s, 32).unwrap();
        assert!(validate_jnode_header(&parse(br#"{"format":"archsig.archmap/2","semantics":"archsig/0.6.0"}"#), "archsig.archmap/2", "base ArchMap").is_ok());
        for (raw, expected) in [
            (&br#"{"format":"archsig.archmap/3","semantics":"archsig/0.7.0","future_field":null}"#[..], Code::UnsupportedVersion),
            (br#"{"format":"archsig.archmap/2"}"#, Code::UnsupportedVersion),
            (br#"{"format":"archsig.archmap/2","semantics":"archsig/0.5.0"}"#, Code::UnsupportedVersion),
            (br#"{"format":2,"semantics":"archsig/0.6.0"}"#, Code::Syntax),
        ] {
            assert_eq!(
                validate_jnode_header(&parse(raw), "archsig.archmap/2", "base ArchMap").err().unwrap().0,
                expected
            );
        }
    }
}
