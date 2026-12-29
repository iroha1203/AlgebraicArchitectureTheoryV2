//! 単一パス増分再検証（`archsig verify --from-diff <diff-handle> [--baseline <verify-handle>]`）。
//!
//! 設計規律（fail-closed）:
//! - 各不変条件ごとに、宣言本体・推移参照 `view`・到達可能スキーマ型・参照フィールド値（欠測/由来位置含む）・
//!   `complete`・`bindings`・`violation_limit`・`limits` から正規 SHA-256 `eval_digest` を算出する。
//! - 標準 `verify` は各不変条件の判定結果と `eval_digest` を `certificates["verify_outcomes"]` に永続化する。
//! - `verify --from-diff <h_diff>` は:
//!   1. `<h_diff>` が `diff --impact` 由来であり、`ir_digest` が現行 IR と完全一致することを検証する。
//!   2. 先行 `verify` ベースライン（`--baseline` 明示または `.archsig/store/h_ver_*.json` 自動決定論探索）を検証し、
//!      非影響不変条件すべての `eval_digest` が現行 IR と一致することを検証する（不一致・欠落・改ざん時は fail-closed。
//!      自動探索時は `(ancestor_distance, is_incremental, handle)` 最小の改ざん検証済みベースラインを決定論選択し、`(0, false)` 一致で早期打ち切りする）。
//!   3. 影響を受けた不変条件のみを再評価し、非影響不変条件の確定判定（`established` / `not_applicable` / `refuted`）を
//!      再評価せずに引き継いで単一パスで全件 `verify` と同値の統合結果を返す。

use archsig_common::canonical::{CanonicalJsonHasher, sha256_digest};
use archsig_eval::{InvariantEvalOutcome, InvariantStatus, ViolationLimit, format_ir_value};
use archsig_ir::model::{FieldState, IrCompleteDecl, IrSubject};
use archsig_ir::store::{
    HandleRef, load_handle_certificate_fields_verified, load_handle_certificate_verified,
};
use archsig_ir::{
    Finding, IrError, IrInvariant, IrResult, IrValue, ProvenanceRef, TypedExpr, TypedExprKind,
    TypedQuantDomain, UnifiedIr, Verdict, WireJson, WireJsonExt, format_resolved_type,
    format_typed_expr, visit_typed_expr,
};
use archsig_lang::check::schema::ResolvedType;
use num_traits::ToPrimitive;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub(crate) const VERIFY_OUTCOMES_FORMAT_VERSION: u64 = 1;

#[derive(Clone, Debug)]
pub(crate) struct InheritedInvariantOutcome {
    pub qname: String,
    pub eval_digest: String,
    pub status: String,
    pub checked_tuples: usize,
    pub not_applicable_tuples: usize,
    pub reported_violations: usize,
    pub total_violations: usize,
    pub truncated: bool,
    pub findings: Vec<Finding>,
}

#[derive(Clone, Debug)]
pub(crate) struct IncrementalPlan {
    pub from_diff_handle: String,
    pub baseline_handle: Option<String>,
    pub affected_invariants: Vec<String>,
    pub inherited: BTreeMap<String, InheritedInvariantOutcome>,
    pub reverify_invariants: Vec<String>,
    pub unmodeled_paths: Vec<String>,
}

impl IncrementalPlan {
    pub(crate) fn to_certificate_wire_json(&self, total_invariants: usize) -> WireJson {
        let inherited_names: Vec<WireJson> =
            self.inherited.keys().cloned().map(WireJson::Str).collect();
        WireJson::obj([
            (
                "from_diff_handle",
                WireJson::Str(self.from_diff_handle.clone()),
            ),
            (
                "baseline_handle",
                match &self.baseline_handle {
                    Some(h) => WireJson::Str(h.clone()),
                    None => WireJson::Null,
                },
            ),
            (
                "affected_invariants",
                WireJson::Arr(
                    self.affected_invariants
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ),
            (
                "reverified_invariants",
                WireJson::Arr(
                    self.reverify_invariants
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ),
            ("inherited_invariants", WireJson::Arr(inherited_names)),
            (
                "unmodeled_paths",
                WireJson::Arr(
                    self.unmodeled_paths
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ),
            ("total_invariants", WireJson::Nat(total_invariants as u64)),
        ])
    }
}

pub(crate) fn violation_limit_wire(limit: ViolationLimit) -> WireJson {
    match limit {
        ViolationLimit::All => WireJson::Str("all".to_owned()),
        ViolationLimit::UpTo(n) => WireJson::Nat(n as u64),
        ViolationLimit::FirstOnly => WireJson::Nat(1),
    }
}

fn bindings_wire(bindings: &BTreeMap<String, (String, String)>) -> WireJson {
    WireJson::Obj(
        bindings
            .iter()
            .map(|(k, (s, sub))| (k.clone(), WireJson::Str(format!("@{s}/{sub}"))))
            .collect(),
    )
}

fn provenance_wire(p: &ProvenanceRef) -> WireJson {
    WireJson::obj([
        ("origin_id", WireJson::Str(p.origin_id.clone())),
        (
            "origin_mode",
            WireJson::Str(p.origin_mode.as_str().to_owned()),
        ),
        (
            "origin_kind",
            WireJson::Str(p.origin_kind.as_str().to_owned()),
        ),
        (
            "anchor_path",
            p.anchor_path
                .as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
        (
            "line_start",
            p.line_start
                .map_or(WireJson::Null, |n| WireJson::Nat(n as u64)),
        ),
        (
            "line_end",
            p.line_end
                .map_or(WireJson::Null, |n| WireJson::Nat(n as u64)),
        ),
    ])
}

fn collect_types_in_resolved_type(ty: &ResolvedType, out: &mut BTreeSet<String>) {
    match ty {
        ResolvedType::Entity(q) | ResolvedType::Arrow(q) | ResolvedType::Ref(q) => {
            out.insert(q.clone());
        }
        ResolvedType::Owned { target, .. } => {
            out.insert(target.clone());
        }
        ResolvedType::Option(inner) | ResolvedType::List(inner) | ResolvedType::Set(inner) => {
            collect_types_in_resolved_type(inner, out);
        }
        ResolvedType::Map(k, v) => {
            collect_types_in_resolved_type(k, out);
            collect_types_in_resolved_type(v, out);
        }
        ResolvedType::Tuple(items) => {
            for item in items {
                collect_types_in_resolved_type(item, out);
            }
        }
        ResolvedType::Fn { params, ret } => {
            for p in params {
                collect_types_in_resolved_type(p, out);
            }
            collect_types_in_resolved_type(ret, out);
        }
        ResolvedType::Data(q) => {
            out.insert(q.clone());
        }
        _ => {}
    }
}

fn collect_ir_value_snapshots(val: &IrValue, snaps: &mut BTreeSet<String>) {
    match val {
        IrValue::SubjectRef { snapshot, .. } => {
            snaps.insert(snapshot.clone());
        }
        IrValue::Some(inner) => collect_ir_value_snapshots(inner, snaps),
        IrValue::Tuple(items) | IrValue::List(items) | IrValue::Set(items) => {
            for item in items {
                collect_ir_value_snapshots(item, snaps);
            }
        }
        IrValue::Map(entries) => {
            for (k, v) in entries {
                collect_ir_value_snapshots(k, snaps);
                collect_ir_value_snapshots(v, snaps);
            }
        }
        IrValue::Ctor { args, .. } => {
            for a in args {
                collect_ir_value_snapshots(a, snaps);
            }
        }
        _ => {}
    }
}

struct InvariantDependencyFootprint {
    views: BTreeSet<String>,
    entity_types: BTreeSet<String>,
    data_types: BTreeSet<String>,
    read_fields: BTreeMap<String, BTreeSet<String>>,
    all_fields_types: BTreeSet<String>,
    has_fn_call: bool,
}

fn collect_expr_footprint(
    expr: &TypedExpr,
    entity_types: &mut BTreeSet<String>,
    data_types: &mut BTreeSet<String>,
    read_fields: &mut BTreeMap<String, BTreeSet<String>>,
    all_fields_types: &mut BTreeSet<String>,
    has_fn_call: &mut bool,
    called_views: &mut Vec<String>,
) {
    visit_typed_expr(expr, &mut |node| {
        let mut tset = BTreeSet::new();
        collect_types_in_resolved_type(&node.ty, &mut tset);
        entity_types.extend(tset);
        match &node.kind {
            TypedExprKind::ViewCall { view_qname, .. } => {
                called_views.push(view_qname.clone());
            }
            TypedExprKind::FieldAccess {
                owner_type_qname,
                field,
                ..
            } => {
                entity_types.insert(owner_type_qname.clone());
                read_fields
                    .entry(owner_type_qname.clone())
                    .or_default()
                    .insert(field.clone());
            }
            TypedExprKind::OwnedAll { target_qname, .. } => {
                entity_types.insert(target_qname.clone());
            }
            TypedExprKind::Quant {
                var_ty,
                domain: TypedQuantDomain::Type(ty),
                ..
            } => {
                collect_types_in_resolved_type(var_ty, entity_types);
                collect_types_in_resolved_type(ty, entity_types);
            }
            TypedExprKind::Quant { var_ty, .. } => {
                collect_types_in_resolved_type(var_ty, entity_types);
            }
            TypedExprKind::FnCall { .. } => {
                // `IrValue::Fn` 本体は `.archmap` の任意フィールド・view を実行時に参照しうるため
                // 関数適用を含む不変条件は保守的に全体 `ir_digest` へ依存させる。
                *has_fn_call = true;
                let mut ftypes = BTreeSet::new();
                collect_types_in_resolved_type(&node.ty, &mut ftypes);
                all_fields_types.extend(ftypes);
            }
            TypedExprKind::Ctor { data_qname, .. } => {
                data_types.insert(data_qname.clone());
            }
            _ => {}
        }
    });
}

fn collect_invariant_footprint(
    ir: &UnifiedIr,
    inv: &IrInvariant,
    bindings: &BTreeMap<String, (String, String)>,
) -> InvariantDependencyFootprint {
    let mut views = BTreeSet::new();
    let mut entity_types = BTreeSet::new();
    let mut data_types = BTreeSet::new();
    let mut read_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_fields_types = BTreeSet::new();
    let mut has_fn_call = false;

    for (_, ty) in &inv.entity_params {
        collect_types_in_resolved_type(ty, &mut entity_types);
    }
    for (_, ty) in &inv.scalar_params {
        collect_types_in_resolved_type(ty, &mut entity_types);
    }
    for (tq, f) in &inv.support_fields {
        entity_types.insert(tq.clone());
        read_fields.entry(tq.clone()).or_default().insert(f.clone());
    }
    for (snap_id, subj_id) in bindings.values() {
        if let Some(snap) = ir.object_model.snapshots.get(snap_id)
            && let Some(subj) = snap.subjects.get(subj_id)
        {
            entity_types.insert(subj.type_qname.clone());
        }
    }

    let mut view_queue: Vec<String> = inv.referenced_views.iter().cloned().collect();
    if let Some(w) = &inv.when_expr {
        collect_expr_footprint(
            w,
            &mut entity_types,
            &mut data_types,
            &mut read_fields,
            &mut all_fields_types,
            &mut has_fn_call,
            &mut view_queue,
        );
    }
    collect_expr_footprint(
        &inv.body,
        &mut entity_types,
        &mut data_types,
        &mut read_fields,
        &mut all_fields_types,
        &mut has_fn_call,
        &mut view_queue,
    );

    while let Some(vq) = view_queue.pop() {
        if !views.insert(vq.clone()) {
            continue;
        }
        if let Some(v) = ir.visibility_cover.views.get(&vq) {
            for (_, ty) in &v.params {
                collect_types_in_resolved_type(ty, &mut entity_types);
            }
            collect_types_in_resolved_type(&v.ret_ty, &mut entity_types);
            for (tq, f) in &v.support_fields {
                entity_types.insert(tq.clone());
                read_fields.entry(tq.clone()).or_default().insert(f.clone());
            }
            for rv in &v.referenced_views {
                if !views.contains(rv) {
                    view_queue.push(rv.clone());
                }
            }
            collect_expr_footprint(
                &v.body,
                &mut entity_types,
                &mut data_types,
                &mut read_fields,
                &mut all_fields_types,
                &mut has_fn_call,
                &mut view_queue,
            );
        }
    }

    // `data_types` と `entity_types` を実スキーマ定義に従って分離しつつ、参照されるフィールド型・`data` 構築子引数型も推移追跡する。
    let mut type_queue: Vec<String> = entity_types
        .iter()
        .chain(data_types.iter())
        .cloned()
        .collect();
    let mut visited_types = BTreeSet::new();
    while let Some(tq) = type_queue.pop() {
        if !visited_types.insert(tq.clone()) {
            continue;
        }
        if let Some(dt) = ir.object_model.data_types.get(&tq) {
            data_types.insert(tq.clone());
            for ctor in &dt.ctors {
                for arg_ty in &ctor.args {
                    let mut nested = BTreeSet::new();
                    collect_types_in_resolved_type(arg_ty, &mut nested);
                    for nt in nested {
                        if !visited_types.contains(&nt) {
                            entity_types.insert(nt.clone());
                            type_queue.push(nt);
                        }
                    }
                }
            }
        }
        if let Some(ent) = ir.object_model.entities.get(&tq) {
            let fields_of_interest = read_fields.get(&tq);
            let include_all = all_fields_types.contains(&tq);
            for fdecl in &ent.fields {
                if include_all || fields_of_interest.is_some_and(|fs| fs.contains(&fdecl.name)) {
                    let mut nested = BTreeSet::new();
                    collect_types_in_resolved_type(&fdecl.ty, &mut nested);
                    for nt in nested {
                        if !visited_types.contains(&nt) {
                            entity_types.insert(nt.clone());
                            type_queue.push(nt);
                        }
                    }
                }
            }
        } else if let Some(arr) = ir.object_model.arrows.get(&tq) {
            for nt in [&arr.from_entity, &arr.to_entity] {
                if !visited_types.contains(nt) {
                    entity_types.insert(nt.clone());
                    type_queue.push(nt.clone());
                }
            }
            let fields_of_interest = read_fields.get(&tq);
            let include_all = all_fields_types.contains(&tq);
            for fdecl in &arr.fields {
                if include_all || fields_of_interest.is_some_and(|fs| fs.contains(&fdecl.name)) {
                    let mut nested = BTreeSet::new();
                    collect_types_in_resolved_type(&fdecl.ty, &mut nested);
                    for nt in nested {
                        if !visited_types.contains(&nt) {
                            entity_types.insert(nt.clone());
                            type_queue.push(nt);
                        }
                    }
                }
            }
        }
    }

    entity_types.retain(|t| {
        ir.object_model.entities.contains_key(t) || ir.object_model.arrows.contains_key(t)
    });

    InvariantDependencyFootprint {
        views,
        entity_types,
        data_types,
        read_fields,
        all_fields_types,
        has_fn_call,
    }
}

type SubjectListByType<'a> = BTreeMap<&'a str, Vec<(&'a str, &'a IrSubject)>>;
type CompleteListByType<'a> = BTreeMap<&'a str, Vec<&'a IrCompleteDecl>>;

/// スナップショットごとの型別インデックスと不変メタデータを 1 回だけ構築し、
/// 全不変条件の `eval_digest` 計算を `O(N_inv * N_subjects)` から `O(N_inv + N_subjects)` へ縮減する。
pub(crate) struct EvalDigestContext<'a> {
    ir: &'a UnifiedIr,
    bindings: &'a BTreeMap<String, (String, String)>,
    bindings_doc: WireJson,
    limits_canonical: String,
    subjects_by_snap_type: BTreeMap<&'a str, SubjectListByType<'a>>,
    completes_by_snap_type: BTreeMap<&'a str, CompleteListByType<'a>>,
}

impl<'a> EvalDigestContext<'a> {
    pub(crate) fn new(ir: &'a UnifiedIr, bindings: &'a BTreeMap<String, (String, String)>) -> Self {
        let mut subjects_by_snap_type: BTreeMap<&'a str, SubjectListByType<'a>> = BTreeMap::new();
        let mut completes_by_snap_type: BTreeMap<&'a str, CompleteListByType<'a>> = BTreeMap::new();
        for (sid, snap) in &ir.object_model.snapshots {
            let mut by_ty: SubjectListByType<'a> = BTreeMap::new();
            for (subj_id, subj) in &snap.subjects {
                by_ty
                    .entry(subj.type_qname.as_str())
                    .or_default()
                    .push((subj_id.as_str(), subj));
            }
            subjects_by_snap_type.insert(sid.as_str(), by_ty);
            let mut c_by_ty: CompleteListByType<'a> = BTreeMap::new();
            for c in &snap.completes {
                c_by_ty.entry(c.type_qname.as_str()).or_default().push(c);
            }
            completes_by_snap_type.insert(sid.as_str(), c_by_ty);
        }
        Self {
            ir,
            bindings,
            bindings_doc: bindings_wire(bindings),
            limits_canonical: ir.limits.to_json().canonical(),
            subjects_by_snap_type,
            completes_by_snap_type,
        }
    }

    pub(crate) fn compute_digest(
        &self,
        snap_id: &str,
        inv_qname: &str,
        violation_limit: ViolationLimit,
    ) -> String {
        self.compute_digests_for_labels(snap_id, &[snap_id.to_owned()], inv_qname, violation_limit)
            .into_iter()
            .next()
            .unwrap_or_default()
    }

    pub(crate) fn compute_digests_for_labels(
        &self,
        snap_id: &str,
        label_snap_ids: &[String],
        inv_qname: &str,
        violation_limit: ViolationLimit,
    ) -> Vec<String> {
        let Some(inv) = self.ir.constraint_system.invariants.get(inv_qname) else {
            let d = sha256_digest(format!("missing_invariant:{inv_qname}").as_bytes());
            return vec![d; label_snap_ids.len()];
        };
        let fp = collect_invariant_footprint(self.ir, inv, self.bindings);

        // 対象スナップショットおよび bindings / SubjectRef が参照する全スナップショット集合を収集する。
        let mut snap_queue: Vec<String> = vec![snap_id.to_owned()];
        for (bs, _) in self.bindings.values() {
            snap_queue.push(bs.clone());
        }
        let mut visited_snaps = BTreeSet::new();
        let mut snap_subjects_cache: BTreeMap<String, Option<Vec<(&str, &IrSubject)>>> =
            BTreeMap::new();

        while let Some(sid) = snap_queue.pop() {
            if !visited_snaps.insert(sid.clone()) {
                continue;
            }
            if !self.ir.object_model.snapshots.contains_key(&sid) {
                snap_subjects_cache.insert(sid, None);
                continue;
            }
            let mut matched_subjects: Vec<(&str, &IrSubject)> = Vec::new();
            if let Some(by_ty) = self.subjects_by_snap_type.get(sid.as_str()) {
                for ty_qname in &fp.entity_types {
                    if let Some(list) = by_ty.get(ty_qname.as_str()) {
                        matched_subjects.extend(list.iter().copied());
                    }
                }
            }
            if fp.entity_types.len() > 1 {
                matched_subjects.sort_unstable_by_key(|(id, _)| *id);
            }
            for &(_, subj) in &matched_subjects {
                let include_all = fp.all_fields_types.contains(&subj.type_qname);
                let read_set = fp.read_fields.get(&subj.type_qname);
                for (fname, fstate) in &subj.fields {
                    if !include_all && !read_set.is_some_and(|fs| fs.contains(fname)) {
                        continue;
                    }
                    if let FieldState::Known { value, ty, .. } = fstate
                        && resolved_type_may_contain_subject_ref(ty)
                    {
                        let mut ref_snaps = BTreeSet::new();
                        collect_ir_value_snapshots(value, &mut ref_snaps);
                        for rs in ref_snaps {
                            if !visited_snaps.contains(&rs) {
                                snap_queue.push(rs);
                            }
                        }
                    }
                }
            }
            snap_subjects_cache.insert(sid, Some(matched_subjects));
        }

        let inv_when_fmt = inv.when_expr.as_ref().map(format_typed_expr);
        let inv_body_fmt = format_typed_expr(&inv.body);
        let inv_role_fmt = format!("{:?}", inv.role);

        let mut out = Vec::with_capacity(label_snap_ids.len());
        for label_snap_id in label_snap_ids {
            let mut h = CanonicalJsonHasher::new();
            h.write_raw(b"{");
            let mut first = true;

            // 1. bindings
            h.write_field_key(&mut first, "bindings");
            h.write_json_value(&self.bindings_doc);

            // 2. data_types
            h.write_field_key(&mut first, "data_types");
            h.write_raw(b"[");
            let mut first_dt = true;
            for dq in &fp.data_types {
                if let Some(d) = self.ir.object_model.data_types.get(dq) {
                    h.write_elem_sep(&mut first_dt);
                    h.write_raw(b"{");
                    let mut fd = true;
                    h.write_field_key(&mut fd, "ctors");
                    h.write_raw(b"[");
                    let mut first_c = true;
                    for c in &d.ctors {
                        h.write_elem_sep(&mut first_c);
                        h.write_raw(b"{");
                        let mut fc = true;
                        h.write_field_key(&mut fc, "args");
                        h.write_raw(b"[");
                        let mut first_a = true;
                        for t in &c.args {
                            h.write_elem_sep(&mut first_a);
                            write_resolved_type_json_str(&mut h, t);
                        }
                        h.write_raw(b"]");
                        h.write_field_key(&mut fc, "name");
                        h.write_json_str(&c.name);
                        h.write_raw(b"}");
                    }
                    h.write_raw(b"]");
                    h.write_field_key(&mut fd, "is_finite");
                    h.write_bool(d.is_finite);
                    h.write_field_key(&mut fd, "qname");
                    h.write_json_str(&d.qname);
                    h.write_raw(b"}");
                }
            }
            h.write_raw(b"]");

            // 3. format_version
            h.write_field_key(&mut first, "format_version");
            h.write_u64(VERIFY_OUTCOMES_FORMAT_VERSION);

            // 4. full_ir_digest (optional)
            if fp.has_fn_call {
                h.write_field_key(&mut first, "full_ir_digest");
                h.write_json_str(&self.ir.ir_digest);
            }

            // 5. invariant
            h.write_field_key(&mut first, "invariant");
            h.write_raw(b"{");
            let mut fi = true;
            h.write_field_key(&mut fi, "body");
            h.write_json_str(&inv_body_fmt);
            h.write_field_key(&mut fi, "entity_params");
            h.write_raw(b"[");
            let mut first_ep = true;
            for (n, t) in &inv.entity_params {
                h.write_elem_sep(&mut first_ep);
                write_param_ty_json_str(&mut h, n, t);
            }
            h.write_raw(b"]");
            h.write_field_key(&mut fi, "qname");
            h.write_json_str(&inv.qname);
            h.write_field_key(&mut fi, "role");
            h.write_json_str(&inv_role_fmt);
            h.write_field_key(&mut fi, "scalar_params");
            h.write_raw(b"[");
            let mut first_sp = true;
            for (n, t) in &inv.scalar_params {
                h.write_elem_sep(&mut first_sp);
                write_param_ty_json_str(&mut h, n, t);
            }
            h.write_raw(b"]");
            h.write_field_key(&mut fi, "when");
            match &inv_when_fmt {
                Some(w) => h.write_json_str(w),
                None => h.write_null(),
            }
            h.write_raw(b"}");

            // 6. limits
            h.write_field_key(&mut first, "limits");
            h.write_json_str(&self.limits_canonical);

            // 7. snapshot
            h.write_field_key(&mut first, "snapshot");
            h.write_json_str(label_snap_id);

            // 8. snapshots
            h.write_field_key(&mut first, "snapshots");
            h.write_raw(b"{");
            let mut first_sn = true;
            if label_snap_id == snap_id {
                for (sid, matched_opt) in &snap_subjects_cache {
                    h.write_field_key(&mut first_sn, sid);
                    self.write_snapshot_digest_body(&mut h, sid, matched_opt.as_deref(), &fp);
                }
            } else {
                let mut renamed: Vec<(&str, &str)> = snap_subjects_cache
                    .keys()
                    .filter(|k| k.as_str() != snap_id && k.as_str() != label_snap_id.as_str())
                    .map(|k| (k.as_str(), k.as_str()))
                    .collect();
                if snap_subjects_cache.contains_key(snap_id) {
                    renamed.push((label_snap_id.as_str(), snap_id));
                }
                renamed.sort_unstable_by_key(|(out_k, _)| *out_k);
                for (out_k, src_sid) in renamed {
                    h.write_field_key(&mut first_sn, out_k);
                    let matched_opt = snap_subjects_cache.get(src_sid).and_then(|o| o.as_deref());
                    self.write_snapshot_digest_body(&mut h, src_sid, matched_opt, &fp);
                }
            }
            h.write_raw(b"}");

            // 9. views
            h.write_field_key(&mut first, "views");
            h.write_raw(b"[");
            let mut first_v = true;
            for vq in &fp.views {
                if let Some(v) = self.ir.visibility_cover.views.get(vq) {
                    h.write_elem_sep(&mut first_v);
                    h.write_raw(b"{");
                    let mut fv = true;
                    h.write_field_key(&mut fv, "body");
                    h.write_json_str(&format_typed_expr(&v.body));
                    h.write_field_key(&mut fv, "params");
                    h.write_raw(b"[");
                    let mut first_vp = true;
                    for (n, t) in &v.params {
                        h.write_elem_sep(&mut first_vp);
                        write_param_ty_json_str(&mut h, n, t);
                    }
                    h.write_raw(b"]");
                    h.write_field_key(&mut fv, "qname");
                    h.write_json_str(&v.qname);
                    h.write_field_key(&mut fv, "ret_ty");
                    write_resolved_type_json_str(&mut h, &v.ret_ty);
                    h.write_raw(b"}");
                }
            }
            h.write_raw(b"]");

            // 10. violation_limit
            h.write_field_key(&mut first, "violation_limit");
            match violation_limit {
                ViolationLimit::All => h.write_json_str("all"),
                ViolationLimit::UpTo(n) => h.write_u64(n as u64),
                ViolationLimit::FirstOnly => h.write_u64(1),
            }

            h.write_raw(b"}");
            out.push(h.finish());
        }
        out
    }

    fn write_snapshot_digest_body(
        &self,
        h: &mut CanonicalJsonHasher,
        sid: &str,
        matched_subjects: Option<&[(&str, &IrSubject)]>,
        fp: &InvariantDependencyFootprint,
    ) {
        let Some(snap) = self.ir.object_model.snapshots.get(sid) else {
            h.write_null();
            return;
        };
        let subjects = matched_subjects.unwrap_or(&[]);
        h.write_raw(b"{");
        let mut first_s = true;

        // 1. completes
        h.write_field_key(&mut first_s, "completes");
        let mut complete_docs: Vec<WireJson> = Vec::new();
        if let Some(c_by_ty) = self.completes_by_snap_type.get(sid) {
            for ty_qname in &fp.entity_types {
                if let Some(list) = c_by_ty.get(ty_qname.as_str()) {
                    for c in list {
                        complete_docs.push(WireJson::obj([
                            ("type_qname", WireJson::Str(c.type_qname.clone())),
                            (
                                "filter",
                                c.filter.as_ref().map_or(WireJson::Null, |(k, v)| {
                                    WireJson::Arr(vec![
                                        WireJson::Str(k.clone()),
                                        WireJson::Str(v.clone()),
                                    ])
                                }),
                            ),
                            ("provenance", provenance_wire(&c.provenance)),
                        ]));
                    }
                }
            }
        }
        if complete_docs.len() > 1 {
            complete_docs.sort_by_key(|w| w.to_canonical_json_line());
        }
        h.write_raw(b"[");
        let mut first_c = true;
        for cdoc in &complete_docs {
            h.write_elem_sep(&mut first_c);
            h.write_json_value(cdoc);
        }
        h.write_raw(b"]");

        // 2. mode
        h.write_field_key(&mut first_s, "mode");
        h.write_json_str(snap.mode.as_str());

        // 3. subjects
        h.write_raw(b",\"subjects\":[");
        let mut first_subj = true;
        for &(subj_id, subj) in subjects {
            let include_all = fp.all_fields_types.contains(&subj.type_qname);
            let read_set = fp.read_fields.get(&subj.type_qname);
            h.write_elem_sep(&mut first_subj);

            // arrow_endpoints
            h.write_raw(b"{\"arrow_endpoints\":");
            match &subj.arrow_endpoints {
                Some((f, t)) => {
                    h.write_byte(b'[');
                    match f {
                        Some(s) => h.write_json_str(s),
                        None => h.write_null(),
                    }
                    h.write_byte(b',');
                    match t {
                        Some(s) => h.write_json_str(s),
                        None => h.write_null(),
                    }
                    h.write_byte(b']');
                }
                None => h.write_null(),
            }

            // children
            h.write_raw(b",\"children\":[");
            let mut first_ch = true;
            for ch in &subj.children {
                h.write_elem_sep(&mut first_ch);
                h.write_json_str(ch);
            }

            // fields
            h.write_raw(b"],\"fields\":{");
            let mut first_f = true;
            for (fname, fstate) in &subj.fields {
                if !include_all && !read_set.is_some_and(|rs| rs.contains(fname)) {
                    continue;
                }
                h.write_field_key(&mut first_f, fname);
                match fstate {
                    FieldState::Known {
                        value,
                        ty,
                        provenance,
                    } => {
                        h.write_raw(b"{\"provenance\":");
                        write_provenance_canonical(h, provenance);
                        h.write_raw(b",\"state\":\"known\",\"ty\":");
                        write_resolved_type_json_str(h, ty);
                        h.write_raw(b",\"value\":");
                        write_ir_value_json_str(h, value);
                        h.write_byte(b'}');
                    }
                    FieldState::Missing { ty } => {
                        h.write_raw(b"{\"state\":\"missing\",\"ty\":");
                        write_resolved_type_json_str(h, ty);
                        h.write_byte(b'}');
                    }
                }
            }

            // id
            h.write_raw(b"},\"id\":");
            h.write_json_str(subj_id);

            // is_arrow
            h.write_raw(if subj.is_arrow {
                b",\"is_arrow\":true,\"missing_map_keys\":{"
            } else {
                b",\"is_arrow\":false,\"missing_map_keys\":{"
            });

            // missing_map_keys
            let mut first_mk = true;
            for (fname, keys) in &subj.missing_map_keys {
                if include_all || read_set.is_some_and(|rs| rs.contains(fname)) {
                    h.write_field_key(&mut first_mk, fname);
                    h.write_byte(b'[');
                    let mut first_k = true;
                    for k in keys {
                        h.write_elem_sep(&mut first_k);
                        h.write_json_str(k);
                    }
                    h.write_byte(b']');
                }
            }

            // owned_by
            h.write_raw(b"},\"owned_by\":");
            match &subj.owned_by {
                Some(s) => h.write_json_str(s),
                None => h.write_null(),
            }

            // provenance
            h.write_raw(b",\"provenance\":");
            write_provenance_canonical(h, &subj.provenance);

            // type_qname
            h.write_raw(b",\"type_qname\":");
            h.write_json_str(&subj.type_qname);

            h.write_byte(b'}');
        }
        h.write_raw(b"]}");
    }
}

fn resolved_type_may_contain_subject_ref(ty: &ResolvedType) -> bool {
    !matches!(
        ty,
        ResolvedType::Z
            | ResolvedType::Q
            | ResolvedType::Bool
            | ResolvedType::Text
            | ResolvedType::Unit
            | ResolvedType::Fp(_)
    )
}

#[inline]
fn write_provenance_canonical(h: &mut CanonicalJsonHasher, p: &ProvenanceRef) {
    h.write_raw(b"{\"anchor_path\":");
    match &p.anchor_path {
        Some(s) => h.write_json_str(s),
        None => h.write_null(),
    }
    h.write_raw(b",\"line_end\":");
    match p.line_end {
        Some(n) => h.write_u64(n as u64),
        None => h.write_null(),
    }
    h.write_raw(b",\"line_start\":");
    match p.line_start {
        Some(n) => h.write_u64(n as u64),
        None => h.write_null(),
    }
    h.write_raw(b",\"origin_id\":");
    h.write_json_str(&p.origin_id);
    h.write_raw(b",\"origin_kind\":\"");
    h.write_raw(p.origin_kind.as_str().as_bytes());
    h.write_raw(b"\",\"origin_mode\":\"");
    h.write_raw(p.origin_mode.as_str().as_bytes());
    h.write_raw(b"\"}");
}

fn write_resolved_type_json_str(h: &mut CanonicalJsonHasher, ty: &ResolvedType) {
    match ty {
        ResolvedType::Z => h.write_json_str("Z"),
        ResolvedType::Q => h.write_json_str("Q"),
        ResolvedType::Bool => h.write_json_str("Bool"),
        ResolvedType::Text => h.write_json_str("Text"),
        ResolvedType::Unit => h.write_json_str("Unit"),
        _ => h.write_json_str(&format_resolved_type(ty)),
    }
}

fn write_param_ty_json_str(h: &mut CanonicalJsonHasher, name: &str, ty: &ResolvedType) {
    h.begin_json_str();
    h.write_json_str_body(name);
    h.write_json_str_body(":");
    match ty {
        ResolvedType::Z => h.write_json_str_body("Z"),
        ResolvedType::Q => h.write_json_str_body("Q"),
        ResolvedType::Bool => h.write_json_str_body("Bool"),
        ResolvedType::Text => h.write_json_str_body("Text"),
        ResolvedType::Unit => h.write_json_str_body("Unit"),
        _ => h.write_json_str_body(&format_resolved_type(ty)),
    }
    h.end_json_str();
}

fn write_ir_value_json_str(h: &mut CanonicalJsonHasher, val: &IrValue) {
    match val {
        IrValue::Unit => h.write_json_str("unit"),
        IrValue::Bool(b) => h.write_json_str(if *b { "true" } else { "false" }),
        IrValue::Int(n) => {
            if let Some(i) = n.to_i64() {
                h.begin_json_str();
                h.write_i64(i);
                h.end_json_str();
            } else {
                h.write_json_str(&n.to_string());
            }
        }
        IrValue::SelfSubjectRef(s) | IrValue::Ident(s) => h.write_json_str(s),
        IrValue::None => h.write_json_str("none"),
        _ => h.write_json_str(&format_ir_value(val)),
    }
}

#[derive(Clone, Debug)]
pub(crate) struct PerInvariantOutcomeRecord {
    pub qname: String,
    pub eval_digest: String,
    pub status: String,
    pub checked_tuples: usize,
    pub not_applicable_tuples: usize,
    pub reported_violations: usize,
    pub total_violations: usize,
    pub truncated: bool,
    pub findings: Vec<Finding>,
}

impl PerInvariantOutcomeRecord {
    pub(crate) fn from_eval_outcome_with_ctx(
        digest_ctx: &EvalDigestContext<'_>,
        snap_id: &str,
        violation_limit: ViolationLimit,
        out: &InvariantEvalOutcome,
        findings_for_inv: Vec<Finding>,
    ) -> Self {
        let eval_digest = digest_ctx.compute_digest(snap_id, &out.qname, violation_limit);
        match &out.status {
            InvariantStatus::Established {
                checked_tuples,
                not_applicable_tuples,
            } => {
                let status = if *checked_tuples == 0 && *not_applicable_tuples > 0 {
                    "not_applicable"
                } else {
                    "established"
                };
                Self {
                    qname: out.qname.clone(),
                    eval_digest,
                    status: status.to_owned(),
                    checked_tuples: *checked_tuples,
                    not_applicable_tuples: *not_applicable_tuples,
                    reported_violations: 0,
                    total_violations: 0,
                    truncated: false,
                    findings: Vec::new(),
                }
            }
            InvariantStatus::Refuted {
                violations,
                total_violations,
                truncated,
                ..
            } => Self {
                qname: out.qname.clone(),
                eval_digest,
                status: "refuted".to_owned(),
                checked_tuples: 0,
                not_applicable_tuples: 0,
                reported_violations: violations.len(),
                total_violations: *total_violations,
                truncated: *truncated,
                findings: findings_for_inv,
            },
            InvariantStatus::Undetermined {
                code,
                missing_slots,
                ..
            } => {
                let status = if *code == archsig_ir::UndeterminedCode::UnobservedDependency
                    || !missing_slots.is_empty()
                {
                    "undetermined_missing"
                } else {
                    "undetermined_other"
                };
                Self {
                    qname: out.qname.clone(),
                    eval_digest,
                    status: status.to_owned(),
                    checked_tuples: 0,
                    not_applicable_tuples: 0,
                    reported_violations: 0,
                    total_violations: 0,
                    truncated: false,
                    findings: Vec::new(),
                }
            }
        }
    }

    pub(crate) fn from_inherited(inh: &InheritedInvariantOutcome) -> Self {
        Self {
            qname: inh.qname.clone(),
            eval_digest: inh.eval_digest.clone(),
            status: inh.status.clone(),
            checked_tuples: inh.checked_tuples,
            not_applicable_tuples: inh.not_applicable_tuples,
            reported_violations: inh.reported_violations,
            total_violations: inh.total_violations,
            truncated: inh.truncated,
            findings: inh.findings.clone(),
        }
    }

    fn to_wire_json(&self) -> WireJson {
        WireJson::obj([
            ("qname", WireJson::Str(self.qname.clone())),
            ("eval_digest", WireJson::Str(self.eval_digest.clone())),
            ("status", WireJson::Str(self.status.clone())),
            ("checked_tuples", WireJson::Nat(self.checked_tuples as u64)),
            (
                "not_applicable_tuples",
                WireJson::Nat(self.not_applicable_tuples as u64),
            ),
            (
                "reported_violations",
                WireJson::Nat(self.reported_violations as u64),
            ),
            (
                "total_violations",
                WireJson::Nat(self.total_violations as u64),
            ),
            ("truncated", WireJson::Bool(self.truncated)),
            (
                "findings",
                WireJson::Arr(self.findings.iter().map(Finding::to_wire_json).collect()),
            ),
        ])
    }
}

pub(crate) fn build_verify_outcomes_certificate(
    snap_id: &str,
    bindings: &BTreeMap<String, (String, String)>,
    violation_limit: ViolationLimit,
    overall_verdict: Verdict,
    records: &[PerInvariantOutcomeRecord],
) -> WireJson {
    WireJson::obj([
        (
            "format_version",
            WireJson::Nat(VERIFY_OUTCOMES_FORMAT_VERSION),
        ),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        ("violation_limit", violation_limit_wire(violation_limit)),
        ("bindings", bindings_wire(bindings)),
        ("has_overlay", WireJson::Bool(false)),
        (
            "overall_verdict",
            WireJson::Str(overall_verdict.as_str().to_owned()),
        ),
        (
            "invariants",
            WireJson::Arr(
                records
                    .iter()
                    .map(PerInvariantOutcomeRecord::to_wire_json)
                    .collect(),
            ),
        ),
    ])
}

struct LoadedDiffImpact {
    handle: String,
    affected_law_decls: BTreeSet<String>,
    unmodeled_paths: Vec<String>,
}

fn load_and_validate_diff_handle(
    state_dir: &Path,
    raw_diff_href: &str,
    live_ir_digest: &str,
) -> IrResult<LoadedDiffImpact> {
    let href = HandleRef::parse(raw_diff_href)?;
    if href.candidate_index.is_some() {
        return Err(IrError::usage(
            "invalid_diff_handle",
            format!("`--from-diff` expects a diff handle without `#idx`, got `{raw_diff_href}`"),
        ));
    }
    let (stored, cone_opt, _) = load_handle_certificate_fields_verified(
        state_dir,
        &href.handle,
        "invalidation_cone",
        &["affected_law_decls", "unmodeled_paths"],
    )?;
    if stored.command != "diff" {
        return Err(IrError::invalid(
            "invalid_diff_handle",
            format!(
                "`--from-diff` handle `{}` came from `{}`, expected `diff --impact`",
                stored.handle, stored.command
            ),
        ));
    }
    if stored.ir_digest != live_ir_digest {
        return Err(IrError::invalid(
            "stale_diff_handle",
            format!(
                "diff handle `{}` was computed on ir_digest `{}` which does not match current workspace ir_digest `{live_ir_digest}`; re-run `archsig diff --impact` first",
                stored.handle, stored.ir_digest
            ),
        ));
    }
    let Some(cone_val) = cone_opt.as_ref() else {
        return Err(IrError::invalid(
            "invalid_diff_handle",
            format!(
                "diff handle `{}` does not contain `invalidation_cone` (must be produced by `archsig diff --impact`)",
                stored.handle
            ),
        ));
    };
    let cone = cone_val.as_obj("diff.invalidation_cone")?;
    let affected_raw = cone
        .get("affected_law_decls")
        .ok_or_else(|| {
            IrError::invalid(
                "invalid_diff_handle",
                format!(
                    "diff handle `{}` is missing `invalidation_cone.affected_law_decls`",
                    stored.handle
                ),
            )
        })?
        .as_arr("diff.affected_law_decls")?;
    let mut affected_law_decls = BTreeSet::new();
    for item in affected_raw {
        affected_law_decls.insert(item.as_str("diff.affected_law_decls[]")?.to_owned());
    }
    let mut unmodeled_paths = Vec::new();
    if let Some(up_raw) = cone.get("unmodeled_paths") {
        for item in up_raw.as_arr("diff.unmodeled_paths")? {
            unmodeled_paths.push(item.as_str("diff.unmodeled_paths[]")?.to_owned());
        }
    }
    Ok(LoadedDiffImpact {
        handle: stored.handle,
        affected_law_decls,
        unmodeled_paths,
    })
}

struct ParsedBaseline {
    handle: String,
    ancestor_distance: usize,
    is_incremental: bool,
    outcomes: BTreeMap<String, InheritedInvariantOutcome>,
}

fn snapshot_ancestor_chain(ir: &UnifiedIr, snap_id: &str) -> Vec<String> {
    let mut chain = Vec::new();
    let mut visited = BTreeSet::new();
    let mut cur = Some(snap_id.to_owned());
    while let Some(id) = cur {
        if !visited.insert(id.clone()) {
            break;
        }
        let next = ir
            .object_model
            .snapshots
            .get(&id)
            .and_then(|s| s.extends.clone());
        chain.push(id);
        cur = next;
    }
    chain
}

enum BaselineCheckErr {
    NotVerify,
    NoOutcomes,
    OverlayUsed,
    SnapshotMismatch { expected: String, actual: String },
    BindingsMismatch,
    LimitMismatch,
    MissingInvariant(String),
    DigestMismatch { qname: String },
    Malformed(String),
}

fn try_parse_baseline_handle(
    state_dir: &Path,
    handle_id: &str,
    expected_snap: &str,
    allowed_snaps: &[String],
    expected_bindings_canon: &str,
    expected_limit_canon: &str,
    unaffected_digests: &BTreeMap<String, Vec<String>>,
) -> Result<ParsedBaseline, BaselineCheckErr> {
    let (stored, vo_opt, cert_keys) =
        load_handle_certificate_verified(state_dir, handle_id, "verify_outcomes")
            .map_err(|e| BaselineCheckErr::Malformed(e.message))?;
    if stored.command != "verify" {
        return Err(BaselineCheckErr::NotVerify);
    }
    let Some(vo_val) = vo_opt.as_ref() else {
        return Err(BaselineCheckErr::NoOutcomes);
    };
    let vo = vo_val
        .as_obj("verify_outcomes")
        .map_err(|e| BaselineCheckErr::Malformed(e.message))?;
    let fmt_v = vo
        .get("format_version")
        .and_then(|v| v.as_u64("verify_outcomes.format_version").ok());
    if fmt_v != Some(VERIFY_OUTCOMES_FORMAT_VERSION) {
        return Err(BaselineCheckErr::Malformed(
            "unsupported verify_outcomes.format_version".to_owned(),
        ));
    }
    if matches!(vo.get("has_overlay"), Some(WireJson::Bool(true))) {
        return Err(BaselineCheckErr::OverlayUsed);
    }
    let snap = vo
        .get("snapshot")
        .and_then(|v| v.as_str("verify_outcomes.snapshot").ok())
        .ok_or_else(|| {
            BaselineCheckErr::Malformed("missing verify_outcomes.snapshot".to_owned())
        })?;
    let Some(ancestor_distance) = allowed_snaps.iter().position(|s| s == snap) else {
        return Err(BaselineCheckErr::SnapshotMismatch {
            expected: expected_snap.to_owned(),
            actual: snap.to_owned(),
        });
    };
    let b_wire = vo.get("bindings").ok_or_else(|| {
        BaselineCheckErr::Malformed("missing verify_outcomes.bindings".to_owned())
    })?;
    if b_wire.to_canonical_json_line() != expected_bindings_canon {
        return Err(BaselineCheckErr::BindingsMismatch);
    }
    let lim_wire = vo.get("violation_limit").ok_or_else(|| {
        BaselineCheckErr::Malformed("missing verify_outcomes.violation_limit".to_owned())
    })?;
    if lim_wire.to_canonical_json_line() != expected_limit_canon {
        return Err(BaselineCheckErr::LimitMismatch);
    }
    let invs_arr = vo
        .get("invariants")
        .ok_or_else(|| {
            BaselineCheckErr::Malformed("missing verify_outcomes.invariants".to_owned())
        })?
        .as_arr("verify_outcomes.invariants")
        .map_err(|e| BaselineCheckErr::Malformed(e.message))?;

    // 非影響不変条件のみを抽出し、Finding デシリアライズ前に eval_digest を即照合して早期リジェクトする。
    let mut parsed_map: BTreeMap<String, InheritedInvariantOutcome> = BTreeMap::new();
    for item in invs_arr {
        let obj = item
            .as_obj("verify_outcomes.invariants[]")
            .map_err(|e| BaselineCheckErr::Malformed(e.message))?;
        let qname = obj
            .get("qname")
            .and_then(|v| v.as_str("qname").ok())
            .ok_or_else(|| BaselineCheckErr::Malformed("missing qname".to_owned()))?;
        let Some(expected_digests) = unaffected_digests.get(qname) else {
            continue;
        };
        let eval_digest = obj
            .get("eval_digest")
            .and_then(|v| v.as_str("eval_digest").ok())
            .ok_or_else(|| BaselineCheckErr::Malformed("missing eval_digest".to_owned()))?;
        let expected_digest = expected_digests
            .get(ancestor_distance)
            .or_else(|| expected_digests.first());
        if expected_digest.map(String::as_str) != Some(eval_digest) {
            return Err(BaselineCheckErr::DigestMismatch {
                qname: qname.to_owned(),
            });
        }
        let status = obj
            .get("status")
            .and_then(|v| v.as_str("status").ok())
            .ok_or_else(|| BaselineCheckErr::Malformed("missing status".to_owned()))?
            .to_owned();
        let checked_tuples = obj
            .get("checked_tuples")
            .and_then(|v| v.as_u64("checked_tuples").ok())
            .unwrap_or(0) as usize;
        let not_applicable_tuples = obj
            .get("not_applicable_tuples")
            .and_then(|v| v.as_u64("not_applicable_tuples").ok())
            .unwrap_or(0) as usize;
        let reported_violations = obj
            .get("reported_violations")
            .and_then(|v| v.as_u64("reported_violations").ok())
            .unwrap_or(0) as usize;
        let total_violations = obj
            .get("total_violations")
            .and_then(|v| v.as_u64("total_violations").ok())
            .unwrap_or(0) as usize;
        let truncated = matches!(obj.get("truncated"), Some(WireJson::Bool(true)));
        let mut findings = Vec::new();
        if let Some(farr) = obj.get("findings") {
            for fitem in farr
                .as_arr("verify_outcomes.invariants[].findings")
                .map_err(|e| BaselineCheckErr::Malformed(e.message))?
            {
                findings.push(
                    Finding::from_wire_json(fitem)
                        .map_err(|e| BaselineCheckErr::Malformed(e.message))?,
                );
            }
        }
        parsed_map.insert(
            qname.to_owned(),
            InheritedInvariantOutcome {
                qname: qname.to_owned(),
                eval_digest: eval_digest.to_owned(),
                status,
                checked_tuples,
                not_applicable_tuples,
                reported_violations,
                total_violations,
                truncated,
                findings,
            },
        );
    }

    if parsed_map.len() < unaffected_digests.len() {
        for qname in unaffected_digests.keys() {
            if !parsed_map.contains_key(qname) {
                return Err(BaselineCheckErr::MissingInvariant(qname.clone()));
            }
        }
    }

    Ok(ParsedBaseline {
        handle: stored.handle,
        ancestor_distance,
        is_incremental: cert_keys.iter().any(|k| k == "incremental_verify"),
        outcomes: parsed_map,
    })
}

pub(crate) struct IncrementalVerifyArgs<'a> {
    pub ir: &'a UnifiedIr,
    pub digest_ctx: &'a EvalDigestContext<'a>,
    pub state_dir: &'a Path,
    pub snap_id: &'a str,
    pub violation_limit: ViolationLimit,
    pub target_names: &'a [String],
    pub raw_diff_href: &'a str,
    pub explicit_baseline: Option<&'a str>,
}

pub(crate) fn plan_incremental_verify(
    args: IncrementalVerifyArgs<'_>,
) -> IrResult<IncrementalPlan> {
    let IncrementalVerifyArgs {
        ir,
        digest_ctx,
        state_dir,
        snap_id,
        violation_limit,
        target_names,
        raw_diff_href,
        explicit_baseline,
    } = args;
    let diff = load_and_validate_diff_handle(state_dir, raw_diff_href, &ir.ir_digest)?;

    let allowed_snaps = snapshot_ancestor_chain(ir, snap_id);

    let mut affected_invariants = Vec::new();
    let mut unaffected_digests: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for qname in target_names {
        if diff.affected_law_decls.contains(qname) {
            affected_invariants.push(qname.clone());
        } else {
            let digs = digest_ctx.compute_digests_for_labels(
                snap_id,
                &allowed_snaps,
                qname,
                violation_limit,
            );
            unaffected_digests.insert(qname.clone(), digs);
        }
    }

    if unaffected_digests.is_empty() && explicit_baseline.is_none() {
        return Ok(IncrementalPlan {
            from_diff_handle: diff.handle,
            baseline_handle: None,
            affected_invariants,
            inherited: BTreeMap::new(),
            reverify_invariants: target_names.to_vec(),
            unmodeled_paths: diff.unmodeled_paths,
        });
    }

    let expected_bindings_canon = digest_ctx.bindings_doc.to_canonical_json_line();
    let expected_limit_canon = violation_limit_wire(violation_limit).to_canonical_json_line();

    let chosen_baseline = if let Some(raw_b) = explicit_baseline {
        let href = HandleRef::parse(raw_b)?;
        if href.candidate_index.is_some() {
            return Err(IrError::usage(
                "invalid_baseline_handle",
                format!("`--baseline` expects a verify handle without `#idx`, got `{raw_b}`"),
            ));
        }
        match try_parse_baseline_handle(
            state_dir,
            &href.handle,
            snap_id,
            &allowed_snaps,
            &expected_bindings_canon,
            &expected_limit_canon,
            &unaffected_digests,
        ) {
            Ok(b) => b,
            Err(BaselineCheckErr::NotVerify) => {
                return Err(IrError::invalid(
                    "invalid_baseline_handle",
                    format!(
                        "`--baseline` handle `{}` is not a `verify` handle",
                        href.handle
                    ),
                ));
            }
            Err(BaselineCheckErr::NoOutcomes) => {
                return Err(IrError::invalid(
                    "invalid_baseline_handle",
                    format!(
                        "`--baseline` handle `{}` does not contain per-invariant `verify_outcomes` (run standard `archsig verify` first)",
                        href.handle
                    ),
                ));
            }
            Err(BaselineCheckErr::OverlayUsed) => {
                return Err(IrError::invalid(
                    "invalid_baseline_handle",
                    format!(
                        "`--baseline` handle `{}` was evaluated with `--on` overlay and cannot serve as a snapshot baseline",
                        href.handle
                    ),
                ));
            }
            Err(BaselineCheckErr::SnapshotMismatch { expected, actual }) => {
                return Err(IrError::invalid(
                    "baseline_snapshot_mismatch",
                    format!(
                        "`--baseline` handle `{}` was evaluated on snapshot `{actual}`, expected `{expected}` (or its `extends` ancestor)",
                        href.handle
                    ),
                ));
            }
            Err(BaselineCheckErr::BindingsMismatch) => {
                return Err(IrError::invalid(
                    "baseline_bindings_mismatch",
                    format!(
                        "`--baseline` handle `{}` has different `--bind` bindings than the current `verify` request",
                        href.handle
                    ),
                ));
            }
            Err(BaselineCheckErr::LimitMismatch) => {
                return Err(IrError::invalid(
                    "baseline_limit_mismatch",
                    format!(
                        "`--baseline` handle `{}` has a different violation limit than the current `verify` request",
                        href.handle
                    ),
                ));
            }
            Err(BaselineCheckErr::MissingInvariant(q)) => {
                return Err(IrError::invalid(
                    "baseline_missing_invariant",
                    format!(
                        "`--baseline` handle `{}` has no recorded outcome for unaffected invariant `{q}`",
                        href.handle
                    ),
                ));
            }
            Err(BaselineCheckErr::DigestMismatch { qname }) => {
                return Err(IrError::invalid(
                    "baseline_digest_mismatch",
                    format!(
                        "unaffected invariant `{qname}` changed since baseline `{}` (per-invariant eval digest mismatch); run full `archsig verify` or re-run `archsig diff --impact`",
                        href.handle
                    ),
                ));
            }
            Err(BaselineCheckErr::Malformed(msg)) => {
                return Err(IrError::invalid(
                    "invalid_baseline_handle",
                    format!("failed to load baseline `{}`: {msg}", href.handle),
                ));
            }
        }
    } else {
        let store_dir = state_dir.join("store");
        archsig_common::fs::reject_symlink_if_exists(&store_dir)
            .map_err(archsig_ir::error::fs_err_to_ir)?;
        let mut handle_ids = Vec::new();
        if store_dir.is_dir()
            && let Ok(entries) = std::fs::read_dir(&store_dir)
        {
            for entry in entries.flatten() {
                let name = entry.file_name();
                let s = name.to_string_lossy();
                if let Some(stem) = s.strip_suffix(".json")
                    && stem.starts_with("h_ver_")
                {
                    handle_ids.push(stem.to_owned());
                }
            }
        }
        handle_ids.sort();
        // 決定論的優先順位 `(ancestor_distance, is_incremental, handle)` の最小要素を探す。
        // `handle_ids` は辞書順ソート済みのため、`(0, false, hid)` に最初に一致した時点でそれが一意の最小候補となり
        // 残余の履歴ハンドルを走査せずに安全に打ち切れる（改ざん検証 + eval_digest 一致により結果は決定論的に一意）。
        let mut best: Option<ParsedBaseline> = None;
        for hid in handle_ids {
            if let Ok(pb) = try_parse_baseline_handle(
                state_dir,
                &hid,
                snap_id,
                &allowed_snaps,
                &expected_bindings_canon,
                &expected_limit_canon,
                &unaffected_digests,
            ) {
                let is_optimal = pb.ancestor_distance == 0 && !pb.is_incremental;
                let replace = match &best {
                    None => true,
                    Some(cur) => {
                        (pb.ancestor_distance, pb.is_incremental, pb.handle.as_str())
                            < (
                                cur.ancestor_distance,
                                cur.is_incremental,
                                cur.handle.as_str(),
                            )
                    }
                };
                if replace {
                    best = Some(pb);
                }
                if is_optimal {
                    break;
                }
            }
        }
        best.ok_or_else(|| {
            IrError::invalid(
                "baseline_not_found",
                format!(
                    "no matching prior `verify` baseline handle found for snapshot `{snap_id}` covering all {} unaffected invariant(s) with matching eval digests; run full `archsig verify` first or pass `--baseline <h_ver>`",
                    unaffected_digests.len()
                ),
            )
        })?
    };

    let mut inherited = BTreeMap::new();
    let mut reverify_invariants = Vec::new();
    for qname in target_names {
        if diff.affected_law_decls.contains(qname) {
            reverify_invariants.push(qname.clone());
        } else if let Some(rec) = chosen_baseline.outcomes.get(qname) {
            if matches!(
                rec.status.as_str(),
                "established" | "not_applicable" | "refuted"
            ) {
                inherited.insert(qname.clone(), rec.clone());
            } else {
                // `undetermined_*` は partial / 超評価 / open_domain の整合性を完全に保つため再評価へ回す。
                reverify_invariants.push(qname.clone());
            }
        } else {
            return Err(IrError::invalid(
                "baseline_missing_invariant",
                format!(
                    "baseline `{}` is missing outcome for unaffected invariant `{qname}`",
                    chosen_baseline.handle
                ),
            ));
        }
    }

    Ok(IncrementalPlan {
        from_diff_handle: diff.handle,
        baseline_handle: Some(chosen_baseline.handle),
        affected_invariants,
        inherited,
        reverify_invariants,
        unmodeled_paths: diff.unmodeled_paths,
    })
}

#[cfg(test)]
mod eval_digest_stream_equivalence_tests {
    use super::*;
    use archsig_ir::lower_bundle;
    use archsig_lang::check::check_bundle;
    use archsig_lang::parser::{
        archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
        workspace::parse_workspace_file,
    };
    use archsig_lang::span::SourceFile;

    fn reference_eval_digest(
        ir: &UnifiedIr,
        snap_id: &str,
        label_snap_id: &str,
        inv_qname: &str,
        bindings: &BTreeMap<String, (String, String)>,
        violation_limit: ViolationLimit,
    ) -> String {
        let Some(inv) = ir.constraint_system.invariants.get(inv_qname) else {
            return sha256_digest(format!("missing_invariant:{inv_qname}").as_bytes());
        };
        let fp = collect_invariant_footprint(ir, inv, bindings);

        let mut visited_snaps = BTreeSet::new();
        let mut snap_queue = vec![snap_id.to_owned()];
        for (s, _) in bindings.values() {
            snap_queue.push(s.clone());
        }
        let mut snap_docs: BTreeMap<String, WireJson> = BTreeMap::new();
        while let Some(sid) = snap_queue.pop() {
            if !visited_snaps.insert(sid.clone()) {
                continue;
            }
            let Some(snap) = ir.object_model.snapshots.get(&sid) else {
                snap_docs.insert(sid, WireJson::Null);
                continue;
            };
            let mut subj_docs = Vec::new();
            for (subj_id, subj) in &snap.subjects {
                if !fp.entity_types.contains(&subj.type_qname) {
                    continue;
                }
                let include_all = fp.all_fields_types.contains(&subj.type_qname);
                let read_set = fp.read_fields.get(&subj.type_qname);
                let mut fields_obj = BTreeMap::new();
                for (fname, fstate) in &subj.fields {
                    if !include_all && !read_set.is_some_and(|rs| rs.contains(fname)) {
                        continue;
                    }
                    let fw = match fstate {
                        FieldState::Known {
                            value,
                            ty,
                            provenance,
                        } => {
                            let mut ref_snaps = BTreeSet::new();
                            collect_ir_value_snapshots(value, &mut ref_snaps);
                            for rs in ref_snaps {
                                if !visited_snaps.contains(&rs) {
                                    snap_queue.push(rs);
                                }
                            }
                            WireJson::obj([
                                ("state", WireJson::Str("known".to_owned())),
                                ("ty", WireJson::Str(format_resolved_type(ty))),
                                ("value", WireJson::Str(format_ir_value(value))),
                                ("provenance", provenance_wire(provenance)),
                            ])
                        }
                        FieldState::Missing { ty } => WireJson::obj([
                            ("state", WireJson::Str("missing".to_owned())),
                            ("ty", WireJson::Str(format_resolved_type(ty))),
                        ]),
                    };
                    fields_obj.insert(fname.clone(), fw);
                }
                let mut missing_keys_obj = BTreeMap::new();
                for (fname, keys) in &subj.missing_map_keys {
                    if include_all || read_set.is_some_and(|rs| rs.contains(fname)) {
                        missing_keys_obj.insert(
                            fname.clone(),
                            WireJson::Arr(keys.iter().cloned().map(WireJson::Str).collect()),
                        );
                    }
                }
                subj_docs.push(WireJson::obj([
                    ("id", WireJson::Str(subj_id.clone())),
                    ("type_qname", WireJson::Str(subj.type_qname.clone())),
                    ("is_arrow", WireJson::Bool(subj.is_arrow)),
                    (
                        "arrow_endpoints",
                        subj.arrow_endpoints
                            .as_ref()
                            .map_or(WireJson::Null, |(f, t)| {
                                WireJson::Arr(vec![
                                    f.as_ref()
                                        .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
                                    t.as_ref()
                                        .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
                                ])
                            }),
                    ),
                    (
                        "owned_by",
                        subj.owned_by
                            .as_ref()
                            .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
                    ),
                    (
                        "children",
                        WireJson::Arr(subj.children.iter().cloned().map(WireJson::Str).collect()),
                    ),
                    ("provenance", provenance_wire(&subj.provenance)),
                    ("fields", WireJson::Obj(fields_obj.into())),
                    ("missing_map_keys", WireJson::Obj(missing_keys_obj.into())),
                ]));
            }
            let mut complete_docs = Vec::new();
            for c in &snap.completes {
                if fp.entity_types.contains(&c.type_qname) {
                    complete_docs.push(WireJson::obj([
                        ("type_qname", WireJson::Str(c.type_qname.clone())),
                        (
                            "filter",
                            c.filter.as_ref().map_or(WireJson::Null, |(k, v)| {
                                WireJson::Arr(vec![
                                    WireJson::Str(k.clone()),
                                    WireJson::Str(v.clone()),
                                ])
                            }),
                        ),
                        ("provenance", provenance_wire(&c.provenance)),
                    ]));
                }
            }
            complete_docs.sort_by_key(|w| w.to_canonical_json_line());
            snap_docs.insert(
                sid,
                WireJson::obj([
                    ("mode", WireJson::Str(snap.mode.as_str().to_owned())),
                    ("subjects", WireJson::Arr(subj_docs)),
                    ("completes", WireJson::Arr(complete_docs)),
                ]),
            );
        }

        let mut renamed_snaps = BTreeMap::new();
        for (sid, doc) in snap_docs {
            if label_snap_id != snap_id && sid == label_snap_id {
                continue;
            }
            let key = if sid == snap_id {
                label_snap_id.to_owned()
            } else {
                sid
            };
            renamed_snaps.insert(key, doc);
        }

        let mut view_docs = Vec::new();
        for vq in &fp.views {
            if let Some(v) = ir.visibility_cover.views.get(vq) {
                view_docs.push(WireJson::obj([
                    ("qname", WireJson::Str(v.qname.clone())),
                    (
                        "params",
                        WireJson::Arr(
                            v.params
                                .iter()
                                .map(|(n, t)| {
                                    WireJson::Str(format!("{n}:{}", format_resolved_type(t)))
                                })
                                .collect(),
                        ),
                    ),
                    ("ret_ty", WireJson::Str(format_resolved_type(&v.ret_ty))),
                    ("body", WireJson::Str(format_typed_expr(&v.body))),
                ]));
            }
        }
        let mut data_docs = Vec::new();
        for dq in &fp.data_types {
            if let Some(d) = ir.object_model.data_types.get(dq) {
                data_docs.push(WireJson::obj([
                    ("qname", WireJson::Str(d.qname.clone())),
                    ("is_finite", WireJson::Bool(d.is_finite)),
                    (
                        "ctors",
                        WireJson::Arr(
                            d.ctors
                                .iter()
                                .map(|c| {
                                    WireJson::obj([
                                        ("name", WireJson::Str(c.name.clone())),
                                        (
                                            "args",
                                            WireJson::Arr(
                                                c.args
                                                    .iter()
                                                    .map(|t| WireJson::Str(format_resolved_type(t)))
                                                    .collect(),
                                            ),
                                        ),
                                    ])
                                })
                                .collect(),
                        ),
                    ),
                ]));
            }
        }
        let inv_doc = WireJson::obj([
            ("qname", WireJson::Str(inv.qname.clone())),
            ("role", WireJson::Str(format!("{:?}", inv.role))),
            (
                "entity_params",
                WireJson::Arr(
                    inv.entity_params
                        .iter()
                        .map(|(n, t)| WireJson::Str(format!("{n}:{}", format_resolved_type(t))))
                        .collect(),
                ),
            ),
            (
                "scalar_params",
                WireJson::Arr(
                    inv.scalar_params
                        .iter()
                        .map(|(n, t)| WireJson::Str(format!("{n}:{}", format_resolved_type(t))))
                        .collect(),
                ),
            ),
            (
                "when",
                inv.when_expr
                    .as_ref()
                    .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
            ),
            ("body", WireJson::Str(format_typed_expr(&inv.body))),
        ]);
        let mut pairs = vec![
            (
                "format_version",
                WireJson::Nat(VERIFY_OUTCOMES_FORMAT_VERSION),
            ),
            ("snapshot", WireJson::Str(label_snap_id.to_owned())),
            ("bindings", bindings_wire(bindings)),
            ("violation_limit", violation_limit_wire(violation_limit)),
            ("limits", WireJson::Str(ir.limits.to_json().canonical())),
            ("invariant", inv_doc),
            ("views", WireJson::Arr(view_docs)),
            ("data_types", WireJson::Arr(data_docs)),
            ("snapshots", WireJson::Obj(renamed_snaps.into())),
        ];
        if fp.has_fn_call {
            pairs.push(("full_ir_digest", WireJson::Str(ir.ir_digest.clone())));
        }
        sha256_digest(WireJson::obj(pairs).to_canonical_json_line().as_bytes())
    }

    #[test]
    fn eval_digest_stream_matches_reference_wire_json_across_features_and_extends() {
        let ws_src = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n";
        let schema_src = r#"
schema EqS version 1 {
  data Mode "mode" { Fast "fast"; Safe "safe"; }
  entity Svc "svc" {
    val: Z "val";
    note: Text "note";
    mode: Mode "mode";
    weights: Map<Ref<Svc>, Z> "weights";
  }
  arrow Edge owned by src: Svc "edge" {
    from: Svc;
    to: Svc;
    weight: Z "weight";
  }
}
"#;
        let law_src = r#"
law EqL using EqS {
  view doubled(s: Svc): Z = s.val + s.val;
  invariant required check_svc(s: Svc) when s.mode == Mode.Safe {
    doubled(s) >= 0 and s.note != "bad\"line\n" and s.weights[s] >= 0
  }
  invariant required check_edge(e: Edge) { e.weight >= 1 }
}
"#;
        let map_src = r#"
archmap EqM using EqS {
  origin sa observed via static_analysis @ "src/a\"b.py:1-5";
  snapshot v1 by sa {
    complete Svc by sa @ "src/a\"b.py:1-5";
    subject s1: Svc by sa @ "src/a\"b.py:1-5" {
      val = 10;
      note = "ok\"q\"\nline";
      mode = Mode.Safe;
      weights = map { @v1/s1 => 1, @v1/s2 => 2 };
    }
    subject s2: Svc by sa @ "src/a\"b.py:1-5" {
      val = missing;
      note = "n2";
      mode = Mode.Fast;
      weights = map { @v1/s1 => 2, @v1/s2 => 3 };
    }
    subject e1: Edge owned by s1 by sa @ "src/a\"b.py:1-5" {
      from = s1;
      to = s2;
      weight = 3;
    }
  }
  snapshot v2 extends v1 by sa {
    subject s3: Svc by sa @ "src/a\"b.py:1-5" {
      val = 20;
      note = "n3";
      mode = Mode.Safe;
      weights = map { @v2/s1 => 1, @v2/s2 => 2, @v2/s3 => 3 };
    }
  }
}
"#;
        let f_ws = SourceFile::new(0, "archsig.workspace", ws_src.to_owned());
        let f_sch = SourceFile::new(1, "a.atoms", schema_src.to_owned());
        let f_law = SourceFile::new(2, "a.law", law_src.to_owned());
        let f_map = SourceFile::new(3, "a.archmap", map_src.to_owned());
        let ws_f = parse_workspace_file(&f_ws).expect("ws");
        let sch_f = parse_schema_file(&f_sch).expect("schema");
        let law_f = parse_law_file(&f_law).expect("law");
        let map_f = parse_archmap_file(&f_map).expect("map");
        let checked = check_bundle(
            vec![f_ws, f_sch, f_law, f_map],
            &ws_f,
            &[sch_f],
            &[law_f],
            &[map_f],
            None,
        )
        .expect("check");
        let ir = lower_bundle(&checked, None).expect("ir");

        let bindings = BTreeMap::new();
        let ctx = EvalDigestContext::new(&ir, &bindings);
        let labels = vec!["v2".to_owned(), "v1".to_owned()];

        for inv_qname in ["EqL.check_svc", "EqL.check_edge"] {
            for limit in [
                ViolationLimit::All,
                ViolationLimit::FirstOnly,
                ViolationLimit::UpTo(50),
            ] {
                let got = ctx.compute_digests_for_labels("v2", &labels, inv_qname, limit);
                let expected: Vec<String> = labels
                    .iter()
                    .map(|lbl| reference_eval_digest(&ir, "v2", lbl, inv_qname, &bindings, limit))
                    .collect();
                assert_eq!(
                    got, expected,
                    "EvalDigestContext stream hash diverged from reference WireJson for {inv_qname} ({limit:?})"
                );
            }
        }
    }
}
