//! `solve` が `Refuted` 時の実運用診断ヒント（#8576 事前状態 `goal` 警告・#8577 複数個体同時違反 `--bind` 誘導）。

use crate::shigure_bridge::CompileCtx;
use crate::solve::SolveRequest;
use crate::solve::lower::{LoweredSolveProblem, resolve_entity_tuples};
use archsig_eval::{
    EvalCtx, EvalTrace, EvalVal, InvariantStatus, VerifyEvalOptions, ViolationLimit, eval_expr,
    evaluate_invariants_with_limit,
};
use archsig_ir::{
    DomainFindingCode, Finding, FindingCode, FindingKind, IrChange, IrChangeClause, IrValue,
    NextAction, Severity, SourceLocation, TypedExpr, TypedExprKind, UnifiedIr, WireJson,
    format_typed_expr, provenance_to_location, visit_typed_expr,
};
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::ir::term::{PolyExpr, ScalarLit};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet, HashMap};

const MAX_BIND_NEXT_ACTIONS: usize = 10;
const MAX_HINT_LOCATIONS: usize = 16;

/// `change` 内の `goal` / `invertible` 式が同一 `change` の `allow` 対象スロットを
/// プライムなし（事前状態）のみで参照し、不成立に寄与した場合の診断警告を収集する（#8576）。
pub(crate) fn collect_goal_pre_state_warnings(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    explicit_bindings: &BTreeMap<String, (String, String)>,
    prob_opt: Option<&LoweredSolveProblem>,
) -> Vec<Finding> {
    let mut allowed_target_fields: BTreeSet<(String, String)> = BTreeSet::new();
    let mut allowed_type_fields: BTreeSet<(String, String)> = BTreeSet::new();
    for allow in &ch.allows {
        if !ch.fixed_fields.contains(&allow.type_field) {
            allowed_type_fields.insert(allow.type_field.clone());
        }
    }
    let param_types: BTreeMap<&str, &str> = ch
        .params
        .iter()
        .filter_map(|(n, ty)| ty.target_qname().map(|tq| (n.as_str(), tq)))
        .collect();
    for cl in &ch.clauses {
        if let IrChangeClause::Allow { target, field, .. } = cl {
            let fixed = param_types
                .get(target.as_str())
                .is_some_and(|tq| ch.fixed_fields.contains(&((*tq).to_owned(), field.clone())));
            if !fixed {
                allowed_target_fields.insert((target.clone(), field.clone()));
            }
        }
    }
    if allowed_target_fields.is_empty() && allowed_type_fields.is_empty() {
        return Vec::new();
    }

    let snap = ir.object_model.snapshots.get(snap_id);
    let mut out = Vec::new();

    let clauses: Vec<(&str, usize, &TypedExpr)> = ch
        .goal_exprs
        .iter()
        .enumerate()
        .map(|(i, e)| ("goal", i, e))
        .chain(
            ch.invertible_exprs
                .iter()
                .enumerate()
                .map(|(i, e)| ("invertible", i, e)),
        )
        .collect();

    for (clause_kind, clause_idx, expr) in clauses {
        let mut pre_refs: BTreeSet<(String, String, String)> = BTreeSet::new();
        let mut post_refs: BTreeSet<(String, String, String)> = BTreeSet::new();
        let mut post_type_fields: BTreeSet<(String, String)> = BTreeSet::new();

        visit_typed_expr(expr, &mut |node| {
            if let TypedExprKind::FieldAccess {
                target,
                owner_type_qname,
                field,
                primed,
            } = &node.kind
            {
                let disp_target = match &target.kind {
                    TypedExprKind::Var(v) => v.clone(),
                    _ => format_typed_expr(target),
                };
                if *primed {
                    post_refs.insert((disp_target, owner_type_qname.clone(), field.clone()));
                    post_type_fields.insert((owner_type_qname.clone(), field.clone()));
                } else {
                    let is_allowed = allowed_type_fields
                        .contains(&(owner_type_qname.clone(), field.clone()))
                        || matches!(
                            &target.kind,
                            TypedExprKind::Var(v)
                                if allowed_target_fields.contains(&(v.clone(), field.clone()))
                        );
                    if is_allowed {
                        pre_refs.insert((disp_target, owner_type_qname.clone(), field.clone()));
                    }
                }
            }
        });

        let unprimed_only: Vec<(String, String, String)> = pre_refs
            .into_iter()
            .filter(|(disp, owner_ty, field)| {
                !post_refs.contains(&(disp.clone(), owner_ty.clone(), field.clone()))
                    && !post_type_fields.contains(&(owner_ty.clone(), field.clone()))
            })
            .collect();
        if unprimed_only.is_empty() {
            continue;
        }

        if !clause_contributed_to_refutation(
            ir,
            snap_id,
            ch,
            explicit_bindings,
            prob_opt,
            clause_kind,
            clause_idx,
            expr,
        ) {
            continue;
        }

        let mut slots: Vec<String> = unprimed_only
            .iter()
            .map(|(disp, _, field)| format!("{disp}.{field}"))
            .collect();
        slots.sort();
        slots.dedup();
        let suggested_primed: Vec<String> = slots.iter().map(|s| format!("{s}'")).collect();

        let mut locs: Vec<SourceLocation> = Vec::new();
        if let Some(s) = snap {
            let mut seen_loc = BTreeSet::new();
            for (_, owner_ty, _) in &unprimed_only {
                for subj in s.subjects.values() {
                    if &subj.type_qname == owner_ty
                        && let Some(loc) = provenance_to_location(&subj.provenance)
                    {
                        let key = (loc.path.clone(), loc.line_start, loc.line_end);
                        if seen_loc.insert(key) {
                            locs.push(loc);
                            if locs.len() >= MAX_HINT_LOCATIONS {
                                break;
                            }
                        }
                    }
                }
            }
        }

        let slots_joined = slots.join(", ");
        let primed_joined = suggested_primed.join(", ");
        let hint_detail = format!(
            "`{}` 内の `{clause_kind}` 式（#{clause_idx}）が `allow` 対象スロット `{slots_joined}` をプライムなし（変更前の定数状態）のみで参照しています。変更後の状態に対して制約を課すには `{primed_joined}`（プライム付き）またはデルタ変数式を使用してください。",
            ch.qname
        );
        out.push(Finding {
            id: format!("f_hint_pre_state_{clause_kind}_{clause_idx}"),
            kind: FindingKind::Obstruction,
            severity: Severity::Warning,
            code: FindingCode::Domain(DomainFindingCode::GoalReferencesPreStateOfAllowedSlot),
            title: format!(
                "`{}` の `{clause_kind}` が `allow` 対象 `{slots_joined}` を事前状態（プライムなし）のみで参照しています（事後状態は `{primed_joined}`）",
                ch.qname
            ),
            detail: WireJson::obj([
                ("change", WireJson::Str(ch.qname.clone())),
                ("clause_kind", WireJson::Str(clause_kind.to_owned())),
                ("clause_index", WireJson::Nat(clause_idx as u64)),
                (
                    "slots",
                    WireJson::Arr(slots.into_iter().map(WireJson::Str).collect()),
                ),
                (
                    "suggested_primed_slots",
                    WireJson::Arr(suggested_primed.into_iter().map(WireJson::Str).collect()),
                ),
                ("detail", WireJson::Str(hint_detail)),
            ]),
            locations: locs,
        });
    }

    out
}

#[allow(clippy::too_many_arguments)]
fn clause_contributed_to_refutation(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    explicit_bindings: &BTreeMap<String, (String, String)>,
    prob_opt: Option<&LoweredSolveProblem>,
    clause_kind: &str,
    clause_idx: usize,
    expr: &TypedExpr,
) -> bool {
    if let Some(prob) = prob_opt {
        let prefix = format!("{clause_kind}_{clause_idx}_");
        let mut saw_any = false;
        let mut all_const = true;
        let mut any_const_contradicted = false;

        for c in &prob.equalities {
            if c.label.starts_with(&prefix) {
                saw_any = true;
                match eval_const_poly_expr(&c.poly) {
                    Some(v) => {
                        if !v.is_zero() {
                            any_const_contradicted = true;
                        }
                    }
                    None => all_const = false,
                }
            }
        }
        for c in &prob.inequalities_le_zero {
            if c.label.starts_with(&prefix) {
                saw_any = true;
                match eval_const_poly_expr(&c.poly) {
                    Some(v) => {
                        let violated = if c.strict {
                            !v.is_negative()
                        } else {
                            !v.is_zero() && !v.is_negative()
                        };
                        if violated {
                            any_const_contradicted = true;
                        }
                    }
                    None => all_const = false,
                }
            }
        }
        for c in &prob.invertibles {
            if c.label.starts_with(&prefix) {
                saw_any = true;
                match eval_const_poly_expr(&c.poly) {
                    Some(v) => {
                        if v.is_zero() {
                            any_const_contradicted = true;
                        }
                    }
                    None => all_const = false,
                }
            }
        }

        if saw_any {
            if all_const {
                return any_const_contradicted;
            }
            return true;
        }
    }

    // 有限修復経路または非多項式ゴール: 初期スナップショット上で明示的に `true` へ確定評価される式のみ除外する。
    let Some(snap) = ir.object_model.snapshots.get(snap_id) else {
        return true;
    };
    let entity_params: Vec<_> = ch
        .params
        .iter()
        .filter(|(_, ty)| ty.target_qname().is_some())
        .cloned()
        .collect();
    let Ok(tuples) = resolve_entity_tuples(
        snap_id,
        snap,
        &entity_params,
        explicit_bindings,
        ir.limits.max_enum_points,
    ) else {
        return true;
    };
    if tuples.is_empty() {
        return false;
    }
    let ectx = EvalCtx {
        ir,
        snapshot_id: snap_id,
        overlay: None,
        post_overlay: None,
        excluded_subjects: None,
        control: None,
    };
    let mut all_const_true = true;
    for tup in &tuples {
        let mut env: BTreeMap<String, EvalVal> = BTreeMap::new();
        for (pname, sid) in tup {
            env.insert(
                pname.clone(),
                EvalVal::Known(IrValue::SubjectRef {
                    snapshot: snap_id.to_owned(),
                    subject: sid.clone(),
                }),
            );
        }
        let mut trace = EvalTrace::default();
        match eval_expr(&ectx, expr, &env, &mut trace, 0) {
            Ok(EvalVal::Known(IrValue::Bool(true))) => {}
            Ok(EvalVal::Known(IrValue::Bool(false))) => return true,
            _ => {
                all_const_true = false;
            }
        }
    }
    !all_const_true
}

/// 変数を含まない定数 `PolyExpr` DAG をメモ化付きで厳密 `Rat` 値として評価する（変数・未観測を含む場合は `None`）。
fn eval_const_poly_expr(expr: &PolyExpr) -> Option<Rat> {
    fn go(expr: &PolyExpr, memo: &mut HashMap<*const PolyExpr, Option<Rat>>) -> Option<Rat> {
        let key = std::ptr::from_ref(expr);
        if let Some(cached) = memo.get(&key) {
            return cached.clone();
        }
        let val = match expr {
            PolyExpr::Const(lit) => match lit {
                ScalarLit::Z(n) => Some(Rat::from_int(n.clone())),
                ScalarLit::Q { num, den } => Rat::new(num.clone(), den.clone()),
                ScalarLit::Fp { value, modulus } => {
                    let rem = value % modulus;
                    Some(Rat::from_int(BigInt::from(rem)))
                }
            },
            PolyExpr::Neg(inner) => go(inner, memo).map(|v| -v),
            PolyExpr::Add(lhs, rhs) => Some(go(lhs, memo)? + go(rhs, memo)?),
            PolyExpr::Sub(lhs, rhs) => Some(go(lhs, memo)? - go(rhs, memo)?),
            PolyExpr::Mul(lhs, rhs) => Some(go(lhs, memo)? * go(rhs, memo)?),
            PolyExpr::Pow(base, exp) => {
                let mut b = go(base, memo)?;
                let mut e = *exp;
                let mut acc = Rat::one();
                while e > 0 {
                    if e & 1 == 1 {
                        acc = acc * b.clone();
                    }
                    e >>= 1;
                    if e > 0 {
                        b = b.clone() * b;
                    }
                }
                Some(acc)
            }
            PolyExpr::StateVar(_)
            | PolyExpr::ArgVar(_)
            | PolyExpr::ParamVar(_)
            | PolyExpr::Unobserved { .. } => None,
        };
        memo.insert(key, val.clone());
        val
    }
    let mut memo = HashMap::new();
    go(expr, &mut memo)
}

/// 単一エンティティ引数の `change` に対する `solve` が `Refuted` のとき、
/// スコープ外個体・複数個体の同時違反が原因かどうかを判定し、
/// 構造化 finding と `--bind` による個体別段階修復 `next_actions` を返す（#8577）。
pub(crate) fn analyze_out_of_scope_subject_violations(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    req: &SolveRequest,
    active_targets: &[String],
    certs: &BTreeMap<String, WireJson>,
) -> Option<(Finding, Vec<NextAction>)> {
    if active_targets.is_empty() {
        return None;
    }
    // 純粋な整数可除性障害（SNF divisor > 1、例: 2*d == 1）は単一個体でも真に UNSAT のため除外する。
    if is_pure_snf_divisibility_obstruction(certs) {
        return None;
    }

    let entity_params: Vec<(&str, &str)> = ch
        .params
        .iter()
        .filter_map(|(name, ty)| ty.target_qname().map(|tq| (name.as_str(), tq)))
        .collect();
    if entity_params.len() != 1 {
        return None;
    }
    let (param_name, param_type) = entity_params[0];
    let snap = ctx.ir.object_model.snapshots.get(snap_id)?;

    let eval_opts = VerifyEvalOptions {
        snapshot: Some(snap_id.to_owned()),
        targets: active_targets.to_vec(),
        bindings: BTreeMap::new(),
        overlay: None,
        excluded_subjects: None,
    };
    let outcomes = evaluate_invariants_with_limit(
        ctx.ir,
        &eval_opts,
        Some(ctx.control),
        1,
        ViolationLimit::UpTo(256),
    )
    .ok()?;

    let mut violated_invariants: BTreeSet<String> = BTreeSet::new();
    let mut same_type_violators: BTreeSet<String> = BTreeSet::new();
    let mut other_type_violators: BTreeSet<String> = BTreeSet::new();
    let mut extra_same_type_inv_params: BTreeSet<String> = BTreeSet::new();

    for out in &outcomes {
        if let InvariantStatus::Refuted { violations, .. } = &out.status {
            if violations.is_empty() {
                continue;
            }
            violated_invariants.insert(out.qname.clone());
            if let Some(inv) = ctx.ir.constraint_system.invariants.get(&out.qname)
                && inv.entity_params.len() == 1
                && let Some((inv_p, inv_ty)) = inv.entity_params.first()
                && inv_ty.target_qname() == Some(param_type)
                && inv_p != param_name
            {
                extra_same_type_inv_params.insert(inv_p.clone());
            }
            for v in violations {
                for val in v.bindings.values() {
                    if let Some(sid) = val.subject_ref_id()
                        && let Some(subj) = snap.subjects.get(sid)
                    {
                        if subj.type_qname == param_type {
                            same_type_violators.insert(sid.to_owned());
                        } else {
                            other_type_violators.insert(sid.to_owned());
                        }
                    }
                }
            }
        }
    }

    let bound_subj = req.bindings.get(param_name).map(|(_, s)| s.as_str());
    let out_of_scope_subjects: Vec<String> = match bound_subj {
        Some(bs) => same_type_violators
            .iter()
            .filter(|s| s.as_str() != bs)
            .chain(other_type_violators.iter())
            .cloned()
            .collect(),
        None => {
            if same_type_violators.len() < 2 && other_type_violators.is_empty() {
                return None;
            }
            same_type_violators
                .iter()
                .chain(other_type_violators.iter())
                .cloned()
                .collect()
        }
    };
    if out_of_scope_subjects.is_empty() {
        return None;
    }

    let mut locs: Vec<SourceLocation> = Vec::new();
    let mut seen_loc = BTreeSet::new();
    for sid in &out_of_scope_subjects {
        if let Some(subj) = snap.subjects.get(sid)
            && let Some(loc) = provenance_to_location(&subj.provenance)
        {
            let key = (loc.path.clone(), loc.line_start, loc.line_end);
            if seen_loc.insert(key) {
                locs.push(loc);
                if locs.len() >= MAX_HINT_LOCATIONS {
                    break;
                }
            }
        }
    }

    let inv_list: Vec<String> = violated_invariants.into_iter().collect();
    let subj_preview = if out_of_scope_subjects.len() <= 6 {
        out_of_scope_subjects.join(", ")
    } else {
        format!(
            "{}, ... (+{} more)",
            out_of_scope_subjects[..6].join(", "),
            out_of_scope_subjects.len() - 6
        )
    };
    let detail_msg = match bound_subj {
        Some(bs) => format!(
            "単一エンティティ変更 `{}` は `{param_name}=@{snap_id}/{bs}` のみを変更対象としていますが、スコープ外の {} 個体（{subj_preview}）が既存不変条件（{}）に違反しているため全体成立できません。各違反個体を `--bind` で個別に修復してください。",
            ch.qname,
            out_of_scope_subjects.len(),
            inv_list.join(", ")
        ),
        None => format!(
            "単一エンティティ変更 `{}` に対し、複数個体（{} 件: {subj_preview}）が同時に既存不変条件（{}）へ違反しています。単一変更パラメータで全個体を同時に修復できないため、`--bind {param_name}=@{snap_id}/<subject>` で違反個体ごとに段階修復してください。",
            ch.qname,
            out_of_scope_subjects.len(),
            inv_list.join(", ")
        ),
    };

    let finding = Finding {
        id: "f_out_of_scope_subjects".to_owned(),
        kind: FindingKind::Obstruction,
        severity: Severity::Warning,
        code: FindingCode::Domain(DomainFindingCode::OutOfScopeSubjectViolations),
        title: format!(
            "`{}` の単一変更スコープ外または複数個体の同時違反（{} 個体: {subj_preview}）が全体成立を阻害しています",
            ch.qname,
            out_of_scope_subjects.len()
        ),
        detail: WireJson::obj([
            ("change", WireJson::Str(ch.qname.clone())),
            ("snapshot", WireJson::Str(snap_id.to_owned())),
            (
                "out_of_scope_subjects",
                WireJson::Arr(
                    out_of_scope_subjects
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ),
            (
                "violated_invariants",
                WireJson::Arr(inv_list.iter().cloned().map(WireJson::Str).collect()),
            ),
            ("detail", WireJson::Str(detail_msg)),
        ]),
        locations: locs,
    };

    let mut next_actions = Vec::new();
    let bind_candidates: Vec<&String> = same_type_violators
        .iter()
        .filter(|s| bound_subj.is_none_or(|bs| s.as_str() != bs))
        .take(MAX_BIND_NEXT_ACTIONS)
        .collect();
    let total_bind_targets = same_type_violators
        .iter()
        .filter(|s| bound_subj.is_none_or(|bs| s.as_str() != bs))
        .count();

    for sid in bind_candidates {
        let mut cmd = format!("archsig solve --change {} --snapshot {snap_id}", ch.qname);
        if let Some(lm) = &req.law_module {
            cmd.push_str(&format!(" --law-module {lm}"));
        }
        for tgt in &req.targets {
            cmd.push_str(&format!(" --target {tgt}"));
        }
        cmd.push_str(&format!(" --bind {param_name}=@{snap_id}/{sid}"));
        for extra_p in &extra_same_type_inv_params {
            cmd.push_str(&format!(" --bind {extra_p}=@{snap_id}/{sid}"));
        }
        next_actions.push(NextAction::RunCommand {
            command: cmd,
            reason: format!(
                "repair violating subject `{sid}` individually via `--bind` (1 of {total_bind_targets} violating `{param_type}` subject(s))"
            ),
        });
    }

    if !other_type_violators.is_empty() {
        let others: Vec<&str> = other_type_violators
            .iter()
            .take(6)
            .map(String::as_str)
            .collect();
        next_actions.push(NextAction::RunCommand {
            command: format!("archsig verify --snapshot {snap_id}"),
            reason: format!(
                "resolve violations on other-type subject(s) outside `{}` scope ({}) before re-verifying",
                ch.qname,
                others.join(", ")
            ),
        });
    }

    Some((finding, next_actions))
}

fn is_pure_snf_divisibility_obstruction(certs: &BTreeMap<String, WireJson>) -> bool {
    let Some(WireJson::Obj(w)) = certs.get("empty_witness") else {
        return false;
    };
    let is_snf = matches!(
        w.get("kind"),
        Some(WireJson::Str(k)) if k == "snf_z_inconsistent"
    );
    if !is_snf {
        return false;
    }
    matches!(
        w.get("divisor"),
        Some(WireJson::Str(d)) if d != "0" && d != "1" && d != "-1"
    )
}
