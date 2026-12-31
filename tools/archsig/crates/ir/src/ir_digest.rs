//! 8 コンポーネント `UnifiedIr` の正規 SHA-256 ダイジェスト算出（`Span` 非依存・`Debug` 書式非依存）。

use crate::json_wire::WireJson;
use crate::model::{FieldState, IrValue, UnifiedIr};
use crate::typed::{
    InvariantRole, IrChangeClause, IrCorrClause, IrExposeClause, IrMigrationClause,
    escape_canonical_str, format_resolved_type, format_typed_expr,
};
use archsig_common::canonical::CanonicalJsonHasher;
use archsig_lang::check::archmap::{CheckedBranchVal, DefaultSnapshotResolution};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// `UnifiedIr` とスキーマダイジェストから正規 SHA-256 ダイジェストを直接ストリーミング算出する（`Span` 完全に除外）。
///
/// 中間 `WireJson` 全体ツリーおよび単一巨大 JSON 文字列をアロケートせず、正規 JSON バイト列を直接
/// `CanonicalJsonHasher`（`Sha256`）へ流し込む。
pub(crate) fn compute_ir_digest(
    ir: &UnifiedIr,
    schema_digests: &BTreeMap<String, String>,
) -> String {
    let mut h = CanonicalJsonHasher::new();
    let mut buf = String::with_capacity(256);
    h.write_raw(b"{");
    let mut first = true;

    h.write_field_key(&mut first, "candidates");
    stream_candidates(&mut h, ir, &mut buf);

    h.write_field_key(&mut first, "changes");
    h.write_json_value(&digest_changes(ir));

    h.write_field_key(&mut first, "corrs_and_migs");
    h.write_json_value(&digest_corr_and_mig(ir));

    h.write_field_key(&mut first, "default_snapshot");
    stream_default_snapshot(&mut h, &ir.object_model.default_snapshot);

    h.write_field_key(&mut first, "exposes");
    h.write_json_value(&digest_exposes(ir));

    h.write_field_key(&mut first, "invariants");
    h.write_json_value(&digest_invariants(ir));

    // NOTE (#8627): `ir_digest` はワークスペースの意味的アーキテクチャモデル（Schema/Law/ArchMap）の
    // 同一性を表すため、一時的な実行予算上書き（`--limit KEY=N`）を含む `ir.limits` は含めない。
    // 実行上限によるキャッシュ分離・ハンドル区別・増分検証整合は `CommandCacheKey.limits_digest`、
    // `compute_handle_id(..., &limits_digest)`、および `verify/incremental.rs` の `eval_digest` で独立管理する。

    h.write_field_key(&mut first, "operations");
    h.write_json_value(&digest_operations(ir));

    h.write_field_key(&mut first, "origins");
    stream_origins(&mut h, ir, &mut buf);

    h.write_field_key(&mut first, "schemas");
    h.write_raw(b"[");
    let mut first_schema = true;
    for (k, v) in schema_digests {
        h.write_elem_sep(&mut first_schema);
        h.begin_json_str();
        h.write_json_str_body(k);
        h.write_json_str_body("=");
        h.write_json_str_body(v);
        h.end_json_str();
    }
    h.write_raw(b"]");

    h.write_field_key(&mut first, "snapshots");
    stream_snapshots(&mut h, ir, &mut buf);

    h.write_field_key(&mut first, "traces");
    h.write_json_value(&digest_traces(ir));

    h.write_field_key(&mut first, "views");
    h.write_json_value(&digest_views(ir));

    h.write_field_key(&mut first, "workspace");
    h.write_json_str(&ir.workspace_name);

    h.write_raw(b"}");
    h.finish()
}

fn opt_str_tag(s: Option<&str>) -> String {
    match s {
        Some(v) => format!("some({})", escape_canonical_str(v)),
        None => "none".to_owned(),
    }
}

fn opt_u64_tag(v: Option<u64>) -> String {
    match v {
        Some(n) => format!("some({n})"),
        None => "none".to_owned(),
    }
}

fn opt_usize_tag(v: Option<usize>) -> String {
    match v {
        Some(n) => format!("some({n})"),
        None => "none".to_owned(),
    }
}

fn stream_default_snapshot(h: &mut CanonicalJsonHasher, res: &DefaultSnapshotResolution) {
    h.begin_json_str();
    match res {
        DefaultSnapshotResolution::Unique(id) => {
            h.write_json_str_body("unique:");
            h.write_json_str_body(id);
        }
        DefaultSnapshotResolution::Ambiguous(ids) => {
            h.write_json_str_body("ambiguous:");
            for (i, id) in ids.iter().enumerate() {
                if i > 0 {
                    h.write_json_str_body(",");
                }
                h.write_json_str_body(id);
            }
        }
        DefaultSnapshotResolution::None => h.write_json_str_body("none"),
    }
    h.end_json_str();
}

fn stream_opt_str_tag(h: &mut CanonicalJsonHasher, s: Option<&str>) {
    match s {
        Some(v) => {
            h.write_json_str_body("some(");
            h.write_json_str_body(&escape_canonical_str(v));
            h.write_json_str_body(")");
        }
        None => h.write_json_str_body("none"),
    }
}

fn stream_missing_map_keys(h: &mut CanonicalJsonHasher, m: &BTreeMap<String, BTreeSet<String>>) {
    h.begin_json_str();
    for (ki, (k, vs)) in m.iter().enumerate() {
        if ki > 0 {
            h.write_json_str_body(";");
        }
        h.write_json_str_body(&escape_canonical_str(k));
        h.write_json_str_body(":[");
        for (vi, v) in vs.iter().enumerate() {
            if vi > 0 {
                h.write_json_str_body(",");
            }
            h.write_json_str_body(&escape_canonical_str(v));
        }
        h.write_json_str_body("]");
    }
    h.end_json_str();
}

fn stream_provenance_tag(
    h: &mut CanonicalJsonHasher,
    p: &crate::provenance::ProvenanceRef,
    buf: &mut String,
) {
    h.write_json_str_body(&p.origin_id);
    if let Some(ap) = &p.anchor_path {
        h.write_json_str_body("@");
        h.write_json_str_body(ap);
        if let Some(rl) = &p.range_label {
            h.write_json_str_body(":");
            h.write_json_str_body(rl);
        }
    }
    buf.clear();
    match p.byte_span {
        Some((s, e)) => {
            let _ = write!(buf, "[some({s}..{e})|");
        }
        None => buf.push_str("[none|"),
    }
    match p.line_start {
        Some(n) => {
            let _ = write!(buf, "some({n})..");
        }
        None => buf.push_str("none.."),
    }
    match p.line_end {
        Some(n) => {
            let _ = write!(buf, "some({n})]");
        }
        None => buf.push_str("none]"),
    }
    h.write_json_str_body(buf);
}

/// 指定スナップショット単体の正規 SHA-256 ダイジェストを算出する（他スナップショット追加や `--root` 切替の影響を受けない）。
pub(crate) fn compute_snapshot_model_digest(ir: &UnifiedIr, snapshot_id: &str) -> String {
    let mut h = CanonicalJsonHasher::new();
    let mut buf = String::with_capacity(256);
    h.write_raw(b"{");
    let mut first = true;
    h.write_field_key(&mut first, "snapshot_id");
    h.write_json_str(snapshot_id);
    h.write_field_key(&mut first, "snapshot");
    if let Some(s) = ir.object_model.snapshots.get(snapshot_id) {
        stream_single_snapshot(&mut h, snapshot_id, s, &mut buf, false);
    } else {
        h.write_null();
    }
    h.write_raw(b"}");
    h.finish()
}

/// 指定 Law モジュール・宣言集合の正規 SHA-256 ダイジェストを算出する（無関係なスナップショット追加の影響を受けない）。
pub(crate) fn compute_law_model_digest(
    ir: &UnifiedIr,
    law_module: &str,
    decl_qnames: &[&str],
) -> String {
    let wanted: BTreeSet<&str> = decl_qnames.iter().copied().collect();
    let mod_prefix = format!("{law_module}.");
    let filter_arr = |arr: &WireJson, include_module_prefix: bool| -> WireJson {
        match arr {
            WireJson::Arr(items) => WireJson::Arr(
                items
                    .iter()
                    .filter(|item| {
                        let WireJson::Obj(map) = item else {
                            return false;
                        };
                        let Some(WireJson::Str(q)) = map.get("qname") else {
                            return false;
                        };
                        wanted.contains(q.as_str())
                            || (include_module_prefix && q.starts_with(&mod_prefix))
                    })
                    .cloned()
                    .collect(),
            ),
            other => other.clone(),
        }
    };
    let mut h = CanonicalJsonHasher::new();
    h.write_raw(b"{");
    let mut first = true;
    h.write_field_key(&mut first, "decls");
    h.write_json_value(&WireJson::Arr(
        wanted
            .iter()
            .map(|s| WireJson::Str((*s).to_owned()))
            .collect(),
    ));
    h.write_field_key(&mut first, "invariants");
    h.write_json_value(&filter_arr(&digest_invariants(ir), false));
    h.write_field_key(&mut first, "law_module");
    h.write_json_str(law_module);
    h.write_field_key(&mut first, "operations");
    h.write_json_value(&filter_arr(&digest_operations(ir), false));
    h.write_field_key(&mut first, "views");
    h.write_json_value(&filter_arr(&digest_views(ir), true));
    h.write_raw(b"}");
    h.finish()
}

fn stream_snapshots(h: &mut CanonicalJsonHasher, ir: &UnifiedIr, buf: &mut String) {
    h.write_raw(b"[");
    let mut first_snap = true;
    for (sid, s) in &ir.object_model.snapshots {
        h.write_elem_sep(&mut first_snap);
        stream_single_snapshot(h, sid, s, buf, true);
    }
    h.write_raw(b"]");
}

fn stream_single_snapshot(
    h: &mut CanonicalJsonHasher,
    sid: &str,
    s: &crate::model::IrSnapshot,
    buf: &mut String,
    include_provenance: bool,
) {
    h.write_raw(b"{");
    let mut fs = true;

    h.write_field_key(&mut fs, "completes");
    h.write_raw(b"[");
    let mut first_comp = true;
    for c in &s.completes {
        h.write_elem_sep(&mut first_comp);
        h.begin_json_str();
        h.write_json_str_body(&c.type_qname);
        h.write_json_str_body(":");
        match &c.filter {
            Some((f, sub)) => {
                h.write_json_str_body("where(");
                h.write_json_str_body(f);
                h.write_json_str_body("==");
                h.write_json_str_body(sub);
                h.write_json_str_body(")");
            }
            None => h.write_json_str_body("all"),
        }
        if include_provenance {
            h.write_json_str_body(":");
            stream_provenance_tag(h, &c.provenance, buf);
        }
        h.end_json_str();
    }
    h.write_raw(b"]");

    h.write_field_key(&mut fs, "extends");
    match &s.extends {
        Some(e) => h.write_json_str(e),
        None => h.write_null(),
    }

    h.write_field_key(&mut fs, "id");
    h.write_json_str(sid);

    h.write_field_key(&mut fs, "mode");
    h.write_json_str(s.mode.as_str());

    if include_provenance {
        h.write_field_key(&mut fs, "origin");
        h.begin_json_str();
        stream_provenance_tag(h, &s.provenance, buf);
        h.end_json_str();
    }

    h.write_field_key(&mut fs, "subjects");
    h.write_raw(b"[");
    let mut first_subj = true;
    for (id, subj) in &s.subjects {
        h.write_elem_sep(&mut first_subj);
        h.write_raw(b"{");
        let mut fsub = true;

        h.write_field_key(&mut fsub, "arrow_endpoints");
        match &subj.arrow_endpoints {
            Some((f, t)) => {
                h.begin_json_str();
                stream_opt_str_tag(h, f.as_deref());
                h.write_json_str_body("->");
                stream_opt_str_tag(h, t.as_deref());
                h.end_json_str();
            }
            None => h.write_null(),
        }

        h.write_field_key(&mut fsub, "fields");
        h.write_raw(b"[");
        let mut first_fld = true;
        for (fnm, fstate) in &subj.fields {
            h.write_elem_sep(&mut first_fld);
            h.write_raw(b"{");
            let mut ff = true;
            h.write_field_key(&mut ff, "field");
            h.write_json_str(fnm);
            h.write_field_key(&mut ff, "state");
            h.begin_json_str();
            match fstate {
                FieldState::Known {
                    value,
                    ty,
                    provenance,
                } => {
                    h.write_json_str_body("known:");
                    h.write_json_str_body(&format_ir_value_canonical(
                        &value.resolve_self_snap(sid),
                    ));
                    h.write_json_str_body(":");
                    h.write_json_str_body(&format_resolved_type(ty));
                    if include_provenance {
                        h.write_json_str_body(":");
                        stream_provenance_tag(h, provenance, buf);
                    }
                }
                FieldState::Missing { ty } => {
                    h.write_json_str_body("missing:");
                    h.write_json_str_body(&format_resolved_type(ty));
                }
            }
            h.end_json_str();
            h.write_raw(b"}");
        }
        h.write_raw(b"]");

        h.write_field_key(&mut fsub, "id");
        h.write_json_str(id);

        h.write_field_key(&mut fsub, "is_arrow");
        h.write_bool(subj.is_arrow);

        h.write_field_key(&mut fsub, "missing_keys");
        stream_missing_map_keys(h, &subj.missing_map_keys);

        if include_provenance {
            h.write_field_key(&mut fsub, "origin");
            h.begin_json_str();
            stream_provenance_tag(h, &subj.provenance, buf);
            h.end_json_str();
        }

        h.write_field_key(&mut fsub, "owned_by");
        match &subj.owned_by {
            Some(o) => h.write_json_str(o),
            None => h.write_null(),
        }

        h.write_field_key(&mut fsub, "type");
        h.write_json_str(&subj.type_qname);

        h.write_raw(b"}");
    }
    h.write_raw(b"]");

    h.write_field_key(&mut fs, "using_schemas");
    h.write_raw(b"[");
    let mut first_us = true;
    for us in &s.using_schemas {
        h.write_elem_sep(&mut first_us);
        h.write_json_str(us);
    }
    h.write_raw(b"]");

    h.write_raw(b"}");
}

fn stream_candidates(h: &mut CanonicalJsonHasher, ir: &UnifiedIr, buf: &mut String) {
    h.write_raw(b"{");
    let mut fc = true;

    h.write_field_key(&mut fc, "aliases");
    h.write_raw(b"[");
    let mut first_al = true;
    for (sid, list) in &ir.candidate_family.aliases_by_snapshot {
        for a in list {
            h.write_elem_sep(&mut first_al);
            h.begin_json_str();
            h.write_json_str_body(sid);
            h.write_json_str_body(":");
            h.write_json_str_body(&a.lhs);
            h.write_json_str_body("==");
            h.write_json_str_body(&a.rhs);
            h.write_json_str_body("@");
            stream_provenance_tag(h, &a.provenance, buf);
            h.write_json_str_body("<-");
            h.write_json_str_body(&a.from_snapshot);
            h.end_json_str();
        }
    }
    h.write_raw(b"]");

    h.write_field_key(&mut fc, "field_cands");
    h.write_raw(b"[");
    let mut first_cand = true;
    for (sid, list) in &ir.candidate_family.candidates_by_snapshot {
        for c in list {
            h.write_elem_sep(&mut first_cand);
            h.begin_json_str();
            h.write_json_str_body(sid);
            h.write_json_str_body(":");
            h.write_json_str_body(&c.subject);
            h.write_json_str_body(".");
            h.write_json_str_body(&c.field);
            h.write_json_str_body("=");
            h.write_json_str_body(&format_opt_ir_value(
                c.value
                    .as_ref()
                    .map(|v| v.resolve_self_snap(sid))
                    .as_deref(),
            ));
            h.write_json_str_body("@");
            stream_provenance_tag(h, &c.provenance, buf);
            h.write_json_str_body("<-");
            h.write_json_str_body(&c.from_snapshot);
            h.end_json_str();
        }
    }
    h.write_raw(b"]");

    h.write_field_key(&mut fc, "interpretations");
    h.write_raw(b"[");
    let mut first_it = true;
    for (iid, it) in &ir.candidate_family.interpretations {
        h.write_elem_sep(&mut first_it);
        h.write_raw(b"{");
        let mut fit = true;

        h.write_field_key(&mut fit, "branches");
        h.write_raw(b"[");
        let mut first_br = true;
        for b in &it.branches {
            h.write_elem_sep(&mut first_br);
            h.write_raw(b"{");
            let mut fbr = true;

            h.write_field_key(&mut fbr, "assigns");
            h.write_raw(b"[");
            let mut first_as = true;
            for (s, f, val, a_anc, _) in &b.assigns {
                h.write_elem_sep(&mut first_as);
                h.begin_json_str();
                h.write_json_str_body(s);
                h.write_json_str_body(".");
                h.write_json_str_body(f);
                h.write_json_str_body("=");
                match val {
                    CheckedBranchVal::Value(opt_v) => {
                        h.write_json_str_body(&format_opt_ir_value(
                            opt_v
                                .as_ref()
                                .map(|v| v.resolve_self_snap(&it.on_snapshot))
                                .as_deref(),
                        ));
                    }
                    CheckedBranchVal::Expr(e) => {
                        h.write_json_str_body(&format_typed_expr(e));
                    }
                }
                if let Some(anc) = a_anc {
                    h.write_json_str_body("@");
                    h.write_json_str_body(&anc.raw);
                }
                h.end_json_str();
            }
            h.write_raw(b"]");

            h.write_field_key(&mut fbr, "id");
            h.write_json_str(&b.id);

            h.write_field_key(&mut fbr, "origin");
            if let Some((_, p)) = it.branch_origins.iter().find(|(bid, _)| bid == &b.id) {
                h.begin_json_str();
                stream_provenance_tag(h, p, buf);
                h.end_json_str();
            } else {
                h.write_json_str(&b.by_origin);
            }

            h.write_field_key(&mut fbr, "params");
            h.write_json_str(&format_resolved_params(&b.params));

            h.write_field_key(&mut fbr, "where");
            match &b.where_expr {
                Some(w) => h.write_json_str(&format_typed_expr(w)),
                None => h.write_null(),
            }

            h.write_raw(b"}");
        }
        h.write_raw(b"]");

        h.write_field_key(&mut fit, "id");
        h.write_json_str(iid);

        h.write_field_key(&mut fit, "on_snapshot");
        h.write_json_str(&it.on_snapshot);

        h.write_field_key(&mut fit, "using_schemas");
        h.write_raw(b"[");
        let mut first_us = true;
        for us in &it.using_schemas {
            h.write_elem_sep(&mut first_us);
            h.write_json_str(us);
        }
        h.write_raw(b"]");

        h.write_raw(b"}");
    }
    h.write_raw(b"]");

    h.write_raw(b"}");
}

fn digest_views(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.visibility_cover
            .views
            .iter()
            .map(|(q, v)| {
                WireJson::obj([
                    ("qname", WireJson::Str(q.clone())),
                    ("params", WireJson::Str(format_resolved_params(&v.params))),
                    ("ret_ty", WireJson::Str(format_resolved_type(&v.ret_ty))),
                    (
                        "cost",
                        v.observe_cost
                            .as_ref()
                            .map_or(WireJson::Null, |c| WireJson::Str(c.to_display_string())),
                    ),
                    ("body", WireJson::Str(format_typed_expr(&v.body))),
                ])
            })
            .collect(),
    )
}

fn digest_exposes(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.visibility_cover
            .exposes
            .iter()
            .map(|(q, ex)| {
                let clauses: Vec<WireJson> = ex
                    .clauses
                    .iter()
                    .map(|cl| {
                        let s = match cl {
                            IrExposeClause::Reads(exprs) => {
                                let es: Vec<String> = exprs.iter().map(format_typed_expr).collect();
                                format!("reads:[{}]", es.join(","))
                            }
                            IrExposeClause::OptionalReads { expr, cost } => format!(
                                "opt_reads:{}@{}",
                                format_typed_expr(expr),
                                cost.as_ref().map_or_else(
                                    || "default".to_owned(),
                                    |c| c.to_display_string()
                                )
                            ),
                            IrExposeClause::ObserveCost { expr, cost } => format!(
                                "observe_cost:{}@{}",
                                format_typed_expr(expr),
                                cost.to_display_string()
                            ),
                        };
                        WireJson::Str(s)
                    })
                    .collect();
                WireJson::obj([
                    ("qname", WireJson::Str(q.clone())),
                    ("params", WireJson::Str(format_resolved_params(&ex.params))),
                    ("clauses", WireJson::Arr(clauses)),
                    (
                        "when",
                        ex.when_expr
                            .as_ref()
                            .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
                    ),
                ])
            })
            .collect(),
    )
}

fn digest_invariants(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.constraint_system
            .invariants
            .iter()
            .map(|(q, inv)| {
                let role_s = match inv.role {
                    InvariantRole::Required => "required",
                    InvariantRole::Optional => "optional",
                };
                WireJson::obj([
                    ("qname", WireJson::Str(q.clone())),
                    ("role", WireJson::Str(role_s.to_owned())),
                    (
                        "entity_params",
                        WireJson::Str(format_resolved_params(&inv.entity_params)),
                    ),
                    (
                        "scalar_params",
                        WireJson::Str(format_resolved_params(&inv.scalar_params)),
                    ),
                    ("class", WireJson::Str(inv.expr_class.label())),
                    (
                        "when",
                        inv.when_expr
                            .as_ref()
                            .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
                    ),
                    ("body", WireJson::Str(format_typed_expr(&inv.body))),
                ])
            })
            .collect(),
    )
}

fn digest_operations(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.operation_system
            .operations
            .iter()
            .map(|(q, op)| {
                let mut assigns: Vec<String> = op
                    .post_assigns
                    .iter()
                    .map(|pa| {
                        format!(
                            "{}.{}@{}={}",
                            pa.target,
                            pa.field,
                            pa.owner_type_qname,
                            format_typed_expr(&pa.value)
                        )
                    })
                    .collect();
                assigns.sort();
                WireJson::obj([
                    ("qname", WireJson::Str(q.clone())),
                    ("params", WireJson::Str(format_resolved_params(&op.params))),
                    ("class", WireJson::Str(op.class.as_str().to_owned())),
                    (
                        "when",
                        op.when_expr
                            .as_ref()
                            .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
                    ),
                    (
                        "assigns",
                        WireJson::Arr(assigns.into_iter().map(WireJson::Str).collect()),
                    ),
                ])
            })
            .collect(),
    )
}

fn digest_traces(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.operation_system
            .traces
            .iter()
            .map(|(tid, tr)| {
                let entries: Vec<WireJson> = tr
                    .entries
                    .iter()
                    .map(|e| {
                        let steps: Vec<String> = e
                            .steps
                            .iter()
                            .map(|s| {
                                let args: Vec<String> = s
                                    .args
                                    .iter()
                                    .map(|a| format_opt_ir_value(a.as_ref()))
                                    .collect();
                                format!("{}({})", s.op, args.join(","))
                            })
                            .collect();
                        WireJson::Str(format!(
                            "[{}]=>{}",
                            steps.join(","),
                            format_opt_ir_value(e.output.as_ref())
                        ))
                    })
                    .collect();
                WireJson::obj([
                    ("id", WireJson::Str(tid.clone())),
                    (
                        "origin",
                        WireJson::Str(provenance_digest_tag(&tr.provenance)),
                    ),
                    (
                        "on_types",
                        WireJson::Arr(tr.on_types.iter().cloned().map(WireJson::Str).collect()),
                    ),
                    (
                        "subject",
                        tr.subject
                            .as_ref()
                            .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
                    ),
                    (
                        "observing",
                        WireJson::Str(format_resolved_type(&tr.observing)),
                    ),
                    ("entries", WireJson::Arr(entries)),
                ])
            })
            .collect(),
    )
}

fn digest_changes(ir: &UnifiedIr) -> WireJson {
    WireJson::Arr(
        ir.change_model
            .changes
            .iter()
            .map(|(q, ch)| {
                let clauses: Vec<WireJson> = ch
                    .clauses
                    .iter()
                    .map(|cl| {
                        let s = match cl {
                            IrChangeClause::FixDecl(d) => format!("fix:decl:{d}"),
                            IrChangeClause::FixField {
                                target,
                                owner_type_qname,
                                field,
                            } => {
                                format!("fix:field:{target}.{field}@{owner_type_qname}")
                            }
                            IrChangeClause::Allow {
                                target,
                                owner_type_qname,
                                field,
                                value,
                                cost,
                            } => format!(
                                "allow:{target}.{field}@{owner_type_qname}={}@{}",
                                format_typed_expr(value),
                                cost.as_ref().map_or_else(
                                    || "default".to_owned(),
                                    |c| c.to_display_string()
                                )
                            ),
                            IrChangeClause::ObserveCost { expr, cost } => format!(
                                "observe_cost:{}@{}",
                                format_typed_expr(expr),
                                cost.to_display_string()
                            ),
                            IrChangeClause::Goal(expr) => {
                                format!("goal:{}", format_typed_expr(expr))
                            }
                            IrChangeClause::Invertible(expr) => {
                                format!("invertible:{}", format_typed_expr(expr))
                            }
                        };
                        WireJson::Str(s)
                    })
                    .collect();
                WireJson::obj([
                    ("qname", WireJson::Str(q.clone())),
                    ("params", WireJson::Str(format_resolved_params(&ch.params))),
                    (
                        "default_cost",
                        ch.default_cost
                            .as_ref()
                            .map_or(WireJson::Null, |c| WireJson::Str(c.to_display_string())),
                    ),
                    (
                        "when",
                        ch.when_expr
                            .as_ref()
                            .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
                    ),
                    ("clauses", WireJson::Arr(clauses)),
                    ("rem", WireJson::Bool(ch.has_rem_observation)),
                ])
            })
            .collect(),
    )
}

fn digest_corr_and_mig(ir: &UnifiedIr) -> WireJson {
    let corrs: Vec<WireJson> = ir
        .correspondence_model
        .correspondences
        .iter()
        .map(|(q, c)| {
            let clauses: Vec<WireJson> = c
                .clauses
                .iter()
                .map(|cl| {
                    let s = match cl {
                        IrCorrClause::Map { left, right } => {
                            format!(
                                "map:{}->{}",
                                format_typed_expr(left),
                                format_typed_expr(right)
                            )
                        }
                        IrCorrClause::Lift {
                            target,
                            owner_type_qname,
                            field,
                            expr,
                        } => format!(
                            "lift:{target}.{field}@{owner_type_qname}={}",
                            format_typed_expr(expr)
                        ),
                        IrCorrClause::Domain(expr) => format!("dom:{}", format_typed_expr(expr)),
                        IrCorrClause::Preserve(target) => format!("preserve:{target}"),
                        IrCorrClause::Translate { from_op, to_ops } => {
                            format!("translate:{from_op}->[{}]", to_ops.join(","))
                        }
                        IrCorrClause::CheckWord {
                            name,
                            params,
                            steps,
                        } => {
                            let step_strs: Vec<String> = steps
                                .iter()
                                .map(|st| {
                                    let args: Vec<String> =
                                        st.args.iter().map(format_typed_expr).collect();
                                    format!("{}({})", st.op, args.join(","))
                                })
                                .collect();
                            format!(
                                "cw:{name}({}):[{}]",
                                format_resolved_params(params),
                                step_strs.join(";")
                            )
                        }
                        IrCorrClause::LiftWord {
                            name,
                            params,
                            steps,
                            max_length,
                        } => {
                            let step_strs: Vec<String> = steps
                                .iter()
                                .map(|st| {
                                    let args: Vec<String> =
                                        st.args.iter().map(format_typed_expr).collect();
                                    format!("{}({})", st.op, args.join(","))
                                })
                                .collect();
                            format!(
                                "lw:{name}({}):{}:[{}]",
                                format_resolved_params(params),
                                opt_u64_tag(*max_length),
                                step_strs.join(";")
                            )
                        }
                        IrCorrClause::Symmetry { name, rules } => {
                            let rule_strs: Vec<String> = rules
                                .iter()
                                .map(|r| format!("{}={}", r.lhs, r.rhs))
                                .collect();
                            format!("sym:{name}:[{}]", rule_strs.join(";"))
                        }
                        IrCorrClause::Transition { name } => format!("tr:{name}"),
                        IrCorrClause::AllowSymmetry { names } => {
                            format!("asym:[{}]", names.join(","))
                        }
                    };
                    WireJson::Str(s)
                })
                .collect();
            WireJson::obj([
                ("qname", WireJson::Str(q.clone())),
                (
                    "left_params",
                    WireJson::Str(format_resolved_params(&c.left_params)),
                ),
                (
                    "right_params",
                    WireJson::Str(format_resolved_params(&c.right_params)),
                ),
                (
                    "resolved_params",
                    WireJson::Str(format_resolved_params(&c.params)),
                ),
                ("clauses", WireJson::Arr(clauses)),
            ])
        })
        .collect();
    let migs: Vec<WireJson> = ir
        .correspondence_model
        .migrations
        .iter()
        .map(|(q, m)| {
            let clauses: Vec<WireJson> = m
                .clauses
                .iter()
                .map(|cl| {
                    let s = match cl {
                        IrMigrationClause::MaxConcurrentChanges(value) => format!("mcc:{value}"),
                        IrMigrationClause::MaxTemporaryBridges(value) => format!("mtb:{value}"),
                        IrMigrationClause::MaxSteps(value) => format!("ms:{value}"),
                        IrMigrationClause::Bridge { id, left, right } => {
                            format!("bridge:{id}:{left}:{right}")
                        }
                        IrMigrationClause::Phase {
                            id,
                            resource,
                            when_expr,
                        } => format!(
                            "phase:{id}:{}:{}",
                            opt_u64_tag(*resource),
                            when_expr
                                .as_ref()
                                .map_or_else(String::new, format_typed_expr)
                        ),
                        IrMigrationClause::Step {
                            id,
                            from_phase,
                            to_phase,
                            via,
                            changes,
                            cost,
                            width,
                            after,
                        } => {
                            let ch_strs: Vec<String> = changes
                                .iter()
                                .map(|(t, oq, f)| format!("{t}.{f}@{oq}"))
                                .collect();
                            format!(
                                "step:{id}:{}:{}:{}:[{}]:{}:{}:{}",
                                opt_str_tag(from_phase.as_deref()),
                                opt_str_tag(to_phase.as_deref()),
                                via.as_deref().unwrap_or(""),
                                ch_strs.join(","),
                                cost.as_ref()
                                    .map_or_else(String::new, |c| c.to_display_string()),
                                opt_u64_tag(*width),
                                after.join(",")
                            )
                        }
                    };
                    WireJson::Str(s)
                })
                .collect();
            WireJson::obj([
                ("qname", WireJson::Str(q.clone())),
                ("params", WireJson::Str(format_resolved_params(&m.params))),
                ("clauses", WireJson::Arr(clauses)),
            ])
        })
        .collect();
    WireJson::obj([
        ("corrs", WireJson::Arr(corrs)),
        ("migs", WireJson::Arr(migs)),
    ])
}

fn format_resolved_params(params: &[(String, ResolvedType)]) -> String {
    params
        .iter()
        .map(|(n, t)| format!("{n}:{}", format_resolved_type(t)))
        .collect::<Vec<_>>()
        .join(",")
}

fn format_opt_ir_value(val: Option<&IrValue>) -> String {
    match val {
        Some(v) => format_ir_value_canonical(v),
        None => "missing".to_owned(),
    }
}

pub(crate) fn format_ir_value_canonical(val: &IrValue) -> String {
    match val {
        IrValue::Unit => "()".to_owned(),
        IrValue::Bool(b) => b.to_string(),
        IrValue::Str(s) => escape_canonical_str(s),
        IrValue::Int(n) => n.to_string(),
        IrValue::Rat(r) => r.to_display_string(),
        IrValue::Fp { value, modulus } => format!("fp({value},{modulus})"),
        IrValue::SubjectRef { snapshot, subject } => format!("{snapshot}::{subject}"),
        IrValue::SelfSubjectRef(subject) => format!("self::{subject}"),
        IrValue::Ident(s) => format!("id({s})"),
        IrValue::None => "none".to_owned(),
        IrValue::Some(inner) => format!("some({})", format_ir_value_canonical(inner)),
        IrValue::Tuple(items) => {
            let ss: Vec<String> = items.iter().map(format_ir_value_canonical).collect();
            format!("({})", ss.join(","))
        }
        IrValue::List(items) => {
            let ss: Vec<String> = items.iter().map(format_ir_value_canonical).collect();
            format!("[{}]", ss.join(","))
        }
        IrValue::Set(items) => {
            let ss: Vec<String> = items.iter().map(format_ir_value_canonical).collect();
            format!("{{{}}}", ss.join(","))
        }
        IrValue::Map(pairs) => {
            let ss: Vec<String> = pairs
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{}:{}",
                        format_ir_value_canonical(k),
                        format_ir_value_canonical(v)
                    )
                })
                .collect();
            format!("map{{{}}}", ss.join(","))
        }
        IrValue::Ctor { path, args } => {
            let ss: Vec<String> = args.iter().map(format_ir_value_canonical).collect();
            format!("{path}({})", ss.join(","))
        }
        IrValue::Fn {
            params, body_repr, ..
        } => {
            format!("fn({})=>{body_repr}", params.join(","))
        }
    }
}

fn provenance_digest_tag(p: &crate::provenance::ProvenanceRef) -> String {
    let base = match (&p.anchor_path, &p.range_label) {
        (Some(ap), Some(rl)) => format!("{}@{ap}:{rl}", p.origin_id),
        (Some(ap), None) => format!("{}@{ap}", p.origin_id),
        _ => p.origin_id.clone(),
    };
    let span_s = match p.byte_span {
        Some((s, e)) => format!("some({s}..{e})"),
        None => "none".to_owned(),
    };
    format!(
        "{base}[{span_s}|{}..{}]",
        opt_usize_tag(p.line_start),
        opt_usize_tag(p.line_end)
    )
}

fn stream_origins(h: &mut CanonicalJsonHasher, ir: &UnifiedIr, buf: &mut String) {
    h.write_raw(b"[");
    let mut first_o = true;
    for (oid, pr) in &ir.object_model.origins {
        h.write_elem_sep(&mut first_o);
        h.write_raw(b"{");
        let mut fo = true;

        h.write_field_key(&mut fo, "anchor");
        match &pr.anchor_path {
            Some(p) => h.write_json_str(p),
            None => h.write_null(),
        }

        h.write_field_key(&mut fo, "byte_span");
        buf.clear();
        match pr.byte_span {
            Some((s, e)) => {
                let _ = write!(buf, "some({s}..{e})");
            }
            None => buf.push_str("none"),
        }
        h.write_json_str(buf);

        h.write_field_key(&mut fo, "id");
        h.write_json_str(oid);

        h.write_field_key(&mut fo, "kind");
        h.write_json_str(pr.origin_kind.as_str());

        h.write_field_key(&mut fo, "lines");
        buf.clear();
        match pr.line_start {
            Some(n) => {
                let _ = write!(buf, "some({n})..");
            }
            None => buf.push_str("none.."),
        }
        match pr.line_end {
            Some(n) => {
                let _ = write!(buf, "some({n})");
            }
            None => buf.push_str("none"),
        }
        h.write_json_str(buf);

        h.write_field_key(&mut fo, "mode");
        h.write_json_str(pr.origin_mode.as_str());

        h.write_field_key(&mut fo, "range_label");
        match &pr.range_label {
            Some(l) => h.write_json_str(l),
            None => h.write_null(),
        }

        h.write_raw(b"}");
    }
    h.write_raw(b"]");
}
