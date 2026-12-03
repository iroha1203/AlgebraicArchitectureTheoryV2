//! `archsig tla ingest`: TLC 実行ログと対応表（`archsig.tla-mapping/1`）を解析し、
//! 有限モデル検査の観測事実と反例トレース最終状態を根拠付きで `archsig.archmap/2` へ還流する。

use super::{
    TLA_INGEST_FORMAT, TLA_MAPPING_FORMAT, invalid_issue, jnode_to_json, relative_slash_path,
    write_output_file,
};
use crate::cli::{TlaIngestArgs, active_out_options, emit_progress};
use crate::commands::{CommandOutput, read_bounded};
use crate::run::Signals;
use archsig_common::canonical::{Json, JsonObject, sha256_digest};
use archsig_common::control::Control;
use archsig_common::issue::Code;
use archsig_common::json::{JNode, JValue};
use std::collections::BTreeMap;

struct MappingVar {
    archsig_field: String,
    tla_var: String,
    ty: String,
}

struct ParsedMapping {
    module: String,
    subject: String,
    entity: String,
    correspondence_kind: String,
    variables: Vec<MappingVar>,
    inv_to_law: BTreeMap<String, String>,
    assumptions: Vec<String>,
}

#[derive(Debug)]
struct ParsedTlcLog {
    verdict: &'static str, // "bounded_pass" | "exact_finite_pass" | "counterexample_found"
    violated_invariant: Option<String>,
    deadlock: bool,
    states_generated: u64,
    distinct_states: u64,
    counterexample_length: u64,
    final_state: BTreeMap<String, String>,
    verdict_span: (usize, usize),
    final_state_span: Option<(usize, usize)>,
}

pub fn execute(
    args: &TlaIngestArgs,
    max_file_bytes: u64,
    signals: &mut dyn Signals,
    _control: &Control,
) -> Result<CommandOutput, crate::run::Outcome> {
    emit_progress("tla ingest: reading mapping, TLC log, and base ArchMap");
    let mapping_bytes = read_bounded(&args.mapping, max_file_bytes, signals)?;
    let log_bytes = read_bounded(&args.tlc_log, max_file_bytes, signals)?;
    let map_bytes = read_bounded(&args.archmap, max_file_bytes, signals)?;

    let mapping_jnode = archsig_common::json::parse_with_max_depth(
        &mapping_bytes,
        archsig_common::limits::DEFAULT_MAX_JSON_DEPTH,
    )
    .map_err(|iss| invalid_issue(signals, iss.code, iss.message))?;
    let mapping =
        parse_mapping(&mapping_jnode).map_err(|msg| invalid_issue(signals, Code::Syntax, msg))?;

    let log_text = std::str::from_utf8(&log_bytes).map_err(|err| {
        invalid_issue(
            signals,
            Code::Syntax,
            format!("TLC log must be valid UTF-8: {err}"),
        )
    })?;
    let parsed_log = parse_tlc_log(log_text, &mapping.correspondence_kind)
        .map_err(|msg| invalid_issue(signals, Code::Syntax, msg))?;

    let base_map_jnode = archsig_common::json::parse_with_max_depth(
        &map_bytes,
        archsig_common::limits::DEFAULT_MAX_JSON_DEPTH,
    )
    .map_err(|iss| invalid_issue(signals, iss.code, iss.message))?;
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
    let id_tag = sanitize_id(&snap_id);
    let src_log_id = format!("src_tlc_log_{id_tag}");
    let src_map_id = format!("src_tla_map_{id_tag}");
    let orig_verdict_id = format!("o_tlc_verdict_{id_tag}");
    let orig_ce_id = format!("o_tlc_ce_{id_tag}");

    let violated_law = parsed_log
        .violated_invariant
        .as_deref()
        .and_then(|inv| mapping.inv_to_law.get(inv).cloned());

    let effective_correspondence = if parsed_log.verdict == "counterexample_found" {
        "counterexample_refutation"
    } else {
        mapping.correspondence_kind.as_str()
    };
    let is_bounded_scope = mapping.correspondence_kind != "exact_finite_domain";
    // 不変条件: 有限モデル範囲の TLC 通過を無条件の全称証明へ絶対に昇格させない
    let universal_proof_claimed = false;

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

    // origins[] へ runtime_observation 由来を追記（仮定と対応種別を note へ明記）
    let note = format!(
        "correspondence={effective_correspondence}; verdict={}; bounded={is_bounded_scope}; assumptions=[{}]",
        parsed_log.verdict,
        mapping.assumptions.join(", ")
    );
    let origins_arr = get_mut_array(root_obj, "origins")
        .map_err(|msg| invalid_issue(signals, Code::Syntax, msg))?;
    push_unique_by_id(
        origins_arr,
        &orig_verdict_id,
        Json::obj([
            ("id", Json::str(&orig_verdict_id)),
            ("mode", Json::str("observed")),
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

    // 反例トレースが検出された場合、最終状態の生値を元の ArchSig entity へ写して還流する
    if parsed_log.verdict == "counterexample_found" {
        let ce_span = parsed_log
            .final_state_span
            .unwrap_or(parsed_log.verdict_span);
        push_unique_by_id(
            origins_arr,
            &orig_ce_id,
            Json::obj([
                ("id", Json::str(&orig_ce_id)),
                ("mode", Json::str("observed")),
                (
                    "method",
                    Json::str(format!(
                        "TLC counterexample final state #{} ({})",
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
                                Json::Nat(ce_span.0 as u64),
                                Json::Nat(ce_span.1 as u64),
                            ]),
                        ),
                    ])]),
                ),
                ("note", Json::str(&note)),
            ]),
        )
        .map_err(|msg| invalid_issue(signals, Code::DuplicateFact, msg))?;

        let sub_id = format!("{}_ce", mapping.subject);
        ce_subject_id = Some(sub_id.clone());
        subjects_json.push(Json::obj([
            ("id", Json::str(&sub_id)),
            ("type", Json::str(&mapping.entity)),
            ("origin", Json::str(&orig_ce_id)),
        ]));

        for mv in &mapping.variables {
            let raw_val = parsed_log.final_state.get(&mv.tla_var).ok_or_else(|| {
                invalid_issue(
                    signals,
                    Code::Syntax,
                    format!(
                        "TLC counterexample final state is missing mapped variable `{}` (`{}`)",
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
                ("origin", Json::str(&orig_ce_id)),
            ]));
        }
    }

    // 任意の有限検証メタデータ entity（設計案絞り込み・過大一般化防止 Law 用）
    let mut record_subject_id: Option<String> = None;
    if let Some(rec_ent) = &args.record_entity {
        let rec_sub_id = args
            .record_subject
            .clone()
            .unwrap_or_else(|| format!("rec_{id_tag}"));
        record_subject_id = Some(rec_sub_id.clone());
        subjects_json.push(Json::obj([
            ("id", Json::str(&rec_sub_id)),
            ("type", Json::str(rec_ent)),
            ("origin", Json::str(&orig_verdict_id)),
        ]));
        let rec_atoms: [(&str, Json); 6] = [
            (
                "states_generated",
                Json::str(parsed_log.states_generated.to_string()),
            ),
            (
                "distinct_states",
                Json::str(parsed_log.distinct_states.to_string()),
            ),
            (
                "counterexample_length",
                Json::str(parsed_log.counterexample_length.to_string()),
            ),
            ("is_bounded_scope", Json::Bool(is_bounded_scope)),
            (
                "universal_proof_claimed",
                Json::Bool(universal_proof_claimed),
            ),
            ("correspondence_kind", Json::str(effective_correspondence)),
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

    let out_bytes = format!(
        "{}\n",
        crate::cli::format::render_json_value(&base_json, crate::cli::OutputFormat::Pretty)
    );
    write_output_file(
        &args.out,
        out_bytes.as_bytes(),
        active_out_options(),
        signals,
    )?;

    let mut summary_obj = JsonObject::from([
        ("format".into(), Json::str(TLA_INGEST_FORMAT)),
        ("semantics".into(), Json::str(archsig_input::law::SEMANTICS)),
        ("module".into(), Json::str(&mapping.module)),
        ("verdict".into(), Json::str(parsed_log.verdict)),
        (
            "correspondence_kind".into(),
            Json::str(effective_correspondence),
        ),
        ("is_bounded_scope".into(), Json::Bool(is_bounded_scope)),
        (
            "universal_proof_claimed".into(),
            Json::Bool(universal_proof_claimed),
        ),
        (
            "states_generated".into(),
            Json::Nat(parsed_log.states_generated),
        ),
        (
            "distinct_states".into(),
            Json::Nat(parsed_log.distinct_states),
        ),
        (
            "counterexample_length".into(),
            Json::Nat(parsed_log.counterexample_length),
        ),
        ("deadlock".into(), Json::Bool(parsed_log.deadlock)),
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

fn parse_mapping(node: &JNode) -> Result<ParsedMapping, String> {
    let entries = match &node.value {
        JValue::Obj(e) => e,
        _ => return Err("tla-mapping root must be a JSON object".to_owned()),
    };
    let get_str = |key: &str| -> Result<String, String> {
        entries
            .iter()
            .find(|(k, _)| k == key)
            .and_then(|(_, v)| match &v.value {
                JValue::Str(s) => Some(s.clone()),
                _ => None,
            })
            .ok_or_else(|| format!("tla-mapping missing string field `{key}`"))
    };
    let fmt = get_str("format")?;
    if fmt != TLA_MAPPING_FORMAT {
        return Err(format!(
            "unsupported tla-mapping format `{fmt}` (expected `{TLA_MAPPING_FORMAT}`)"
        ));
    }
    let sem = get_str("semantics")?;
    if sem != archsig_input::law::SEMANTICS {
        return Err(format!("unsupported tla-mapping semantics `{sem}`"));
    }
    let module = get_str("module")?;
    let subject = get_str("subject")?;
    let entity = get_str("entity")?;
    let correspondence_kind = get_str("correspondence_kind")?;

    let mut variables = Vec::new();
    if let Some((
        _,
        JNode {
            value: JValue::Arr(arr),
        },
    )) = entries.iter().find(|(k, _)| k == "variables")
    {
        for item in arr {
            let JValue::Obj(flds) = &item.value else {
                return Err("tla-mapping variables[] element must be an object".to_owned());
            };
            let f = |k: &str| -> Result<String, String> {
                flds.iter()
                    .find(|(fk, _)| fk == k)
                    .and_then(|(_, v)| match &v.value {
                        JValue::Str(s) => Some(s.clone()),
                        _ => None,
                    })
                    .ok_or_else(|| format!("tla-mapping variables[] missing `{k}`"))
            };
            variables.push(MappingVar {
                archsig_field: f("archsig_field")?,
                tla_var: f("tla_var")?,
                ty: f("type")?,
            });
        }
    } else {
        return Err("tla-mapping missing `variables` array".to_owned());
    }

    let mut inv_to_law = BTreeMap::new();
    if let Some((
        _,
        JNode {
            value: JValue::Arr(arr),
        },
    )) = entries.iter().find(|(k, _)| k == "invariants")
    {
        for item in arr {
            if let JValue::Obj(flds) = &item.value {
                let inv =
                    flds.iter()
                        .find(|(k, _)| k == "tla_invariant")
                        .and_then(|(_, v)| match &v.value {
                            JValue::Str(s) => Some(s.clone()),
                            _ => None,
                        });
                let law = flds
                    .iter()
                    .find(|(k, _)| k == "archsig_law")
                    .and_then(|(_, v)| match &v.value {
                        JValue::Str(s) => Some(s.clone()),
                        _ => None,
                    });
                if let (Some(i), Some(l)) = (inv, law) {
                    inv_to_law.insert(i, l);
                }
            }
        }
    }

    let mut assumptions = Vec::new();
    if let Some((
        _,
        JNode {
            value: JValue::Arr(arr),
        },
    )) = entries.iter().find(|(k, _)| k == "assumptions")
    {
        for item in arr {
            if let JValue::Str(s) = &item.value {
                assumptions.push(s.clone());
            }
        }
    }

    Ok(ParsedMapping {
        module,
        subject,
        entity,
        correspondence_kind,
        variables,
        inv_to_law,
        assumptions,
    })
}

fn parse_tlc_log(text: &str, correspondence_kind: &str) -> Result<ParsedTlcLog, String> {
    let mut completed_ok = false;
    let mut violated_invariant: Option<String> = None;
    let mut deadlock = false;
    let mut states_generated: Option<u64> = None;
    let mut distinct_states: Option<u64> = None;
    let mut verdict_span: Option<(usize, usize)> = None;

    let mut current_state_num: Option<u64> = None;
    let mut current_state_start: usize = 0;
    let mut current_state_end: usize = 0;
    let mut current_state_vars: BTreeMap<String, String> = BTreeMap::new();

    let mut last_state_num: u64 = 0;
    let mut last_state_span: Option<(usize, usize)> = None;
    let mut last_state_vars: BTreeMap<String, String> = BTreeMap::new();

    let mut pos: usize = 0;
    for raw_line in text.split_inclusive('\n') {
        let line_start = pos;
        let line_end = pos + raw_line.len();
        pos = line_end;
        let line = raw_line.trim_end_matches(['\r', '\n']);
        let trimmed = line.trim();

        if trimmed.contains("Model checking completed. No error has been found.") {
            completed_ok = true;
            verdict_span = Some((line_start, line_end));
        }
        if let Some(rest) = trimmed.strip_prefix("Error: Invariant ")
            && let Some(inv) = rest.strip_suffix(" is violated.")
        {
            violated_invariant = Some(inv.trim().to_owned());
            verdict_span = Some((line_start, line_end));
        } else if trimmed == "Error: Deadlock reached." {
            deadlock = true;
            verdict_span = Some((line_start, line_end));
        }

        if let Some((generated, dist)) = parse_states_summary_line(trimmed) {
            states_generated = Some(generated);
            distinct_states = Some(dist);
        }

        if let Some(num) = parse_state_header(trimmed) {
            if let Some(prev_num) = current_state_num {
                last_state_num = prev_num;
                last_state_span = Some((current_state_start, current_state_end));
                last_state_vars = std::mem::take(&mut current_state_vars);
            }
            current_state_num = Some(num);
            current_state_start = line_start;
            current_state_end = line_end;
            continue;
        }

        if current_state_num.is_some() {
            if trimmed.is_empty() {
                if let Some(prev_num) = current_state_num.take() {
                    last_state_num = prev_num;
                    last_state_span = Some((current_state_start, current_state_end));
                    last_state_vars = std::mem::take(&mut current_state_vars);
                }
            } else if let Some((var, val)) = parse_state_assignment(trimmed) {
                current_state_vars.insert(var, val);
                current_state_end = line_end;
            } else if let Some(prev_num) = current_state_num.take() {
                last_state_num = prev_num;
                last_state_span = Some((current_state_start, current_state_end));
                last_state_vars = std::mem::take(&mut current_state_vars);
            }
        }
    }

    if let Some(prev_num) = current_state_num {
        last_state_num = prev_num;
        last_state_span = Some((current_state_start, current_state_end));
        last_state_vars = current_state_vars;
    }

    let has_ce = violated_invariant.is_some() || deadlock;
    if completed_ok && !has_ce {
        let (Some(generated), Some(dist)) = (states_generated, distinct_states) else {
            return Err(
                "incomplete TLC log: completion line found without states generated/distinct summary"
                    .to_owned(),
            );
        };
        let verdict = if correspondence_kind == "exact_finite_domain" {
            "exact_finite_pass"
        } else {
            "bounded_pass"
        };
        return Ok(ParsedTlcLog {
            verdict,
            violated_invariant: None,
            deadlock: false,
            states_generated: generated,
            distinct_states: dist,
            counterexample_length: 0,
            final_state: BTreeMap::new(),
            verdict_span: verdict_span.unwrap_or((0, text.len())),
            final_state_span: None,
        });
    }

    if has_ce {
        if last_state_num == 0 || last_state_vars.is_empty() {
            return Err(
                "incomplete TLC log: error reported without a parseable counterexample state trace"
                    .to_owned(),
            );
        }
        let (Some(generated), Some(dist)) = (states_generated, distinct_states) else {
            return Err(
                "incomplete TLC log: counterexample found without states generated/distinct summary"
                    .to_owned(),
            );
        };
        return Ok(ParsedTlcLog {
            verdict: "counterexample_found",
            violated_invariant,
            deadlock,
            states_generated: generated,
            distinct_states: dist,
            counterexample_length: last_state_num,
            final_state: last_state_vars,
            verdict_span: verdict_span.unwrap_or((0, text.len())),
            final_state_span: last_state_span,
        });
    }

    Err(
        "unrecognized or aborted TLC log: neither clean completion nor invariant/deadlock counterexample was found (refusing to treat incomplete run as pass)"
            .to_owned(),
    )
}

fn parse_states_summary_line(trimmed: &str) -> Option<(u64, u64)> {
    // Example: "18 states generated, 12 distinct states found, 0 states left on queue."
    let (gen_part, rest) = trimmed.split_once(" states generated, ")?;
    let (dist_part, _) = rest.split_once(" distinct states found")?;
    let generated = gen_part.trim().replace(',', "").parse::<u64>().ok()?;
    let dist = dist_part.trim().replace(',', "").parse::<u64>().ok()?;
    Some((generated, dist))
}

fn parse_state_header(trimmed: &str) -> Option<u64> {
    let rest = trimmed.strip_prefix("State ")?;
    let (num_str, _) = rest.split_once(':')?;
    num_str.trim().parse::<u64>().ok()
}

fn parse_state_assignment(trimmed: &str) -> Option<(String, String)> {
    let body = trimmed.strip_prefix("/\\").unwrap_or(trimmed).trim();
    let (lhs, rhs) = body.split_once('=')?;
    let var = lhs.trim();
    let val = rhs.trim();
    if var.is_empty()
        || val.is_empty()
        || !var.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return None;
    }
    Some((var.to_owned(), val.to_owned()))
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
