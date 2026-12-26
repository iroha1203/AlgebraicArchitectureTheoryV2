//! 複製余代数直交冪等枝ごとの式特殊化（`If` / `Match` / 離散フィールド評価）および制約分岐統合ヘルパー。

use crate::poly_lower::{PolyLowerEnv, expr_to_poly};
use crate::solve::coalgebra_lower::{
    DiscreteBranch, build_discrete_eval_env, linearize_branch_constraints,
    linearize_branch_polys_weighted,
};
use crate::solve::lower::{LoweredConstraint, SolveLowerOutcome};
use crate::solve::lower_expr::{
    FormulaLowerAcc, MutableScanCtx, TupleEnvArgs, build_tuple_poly_env, collect_poly_missing,
    expr_touches_mutable_or_search, lower_constraint_formula, poly_err_to_solve_outcome,
};
use archsig_common::control::{Checkpoint, Control};
use archsig_eval::{EvalCtx, EvalError, EvalTrace, EvalVal, SlotKey, eval_expr, format_ir_value};
use archsig_ir::{
    BinaryOp, IrChange, IrInvariant, IrRat, IrSnapshot, IrValue, IrView, SourceLocation, TypedExpr,
    TypedExprKind, TypedPattern, TypedPatternKind, UnaryOp, UndeterminedCode, UnifiedIr,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr};
use num_bigint::BigInt;
use num_integer::Integer;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct BranchSpecCtx<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) snap_id: &'a str,
    pub(crate) snap: &'a IrSnapshot,
    pub(crate) module_name: &'a str,
    pub(crate) entity_params: &'a [(String, ResolvedType)],
    pub(crate) numeric_search_vars: &'a [String],
    pub(crate) mutable_type_fields: &'a BTreeSet<(String, String)>,
    pub(crate) separate_pre_post: bool,
    pub(crate) domain: &'a CoeffDomain,
    pub(crate) control: &'a Control,
}

pub(crate) struct BranchFormulaLowerArgs<'a> {
    pub(crate) sctx: &'a BranchSpecCtx<'a>,
    pub(crate) branches: &'a [DiscreteBranch],
    pub(crate) branch_post_maps: &'a [BTreeMap<(String, String), PolyExpr>],
    pub(crate) single_inds: Option<&'a [String]>,
    pub(crate) tup: &'a BTreeMap<String, String>,
    pub(crate) arg_vars: &'a BTreeMap<String, PolyExpr>,
    pub(crate) label_prefix: &'a str,
    pub(crate) locs: &'a [SourceLocation],
}

/// 数値型 `allow` スロット式を各直交冪等枝で特殊化・多項式化し、枝別式と線形化式の対を返す。
pub(crate) struct DiscreteBranchLoopsCfg<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) snap_id: &'a str,
    pub(crate) snap: &'a IrSnapshot,
    pub(crate) entity_params: &'a [(String, ResolvedType)],
    pub(crate) numeric_search_vars: &'a [String],
    pub(crate) numeric_mutable_fields: &'a BTreeSet<(String, String)>,
    pub(crate) branches: &'a [DiscreteBranch],
    pub(crate) branch_post_maps: &'a [BTreeMap<(String, String), PolyExpr>],
    pub(crate) single_inds: Option<&'a [String]>,
    pub(crate) arg_vars: &'a BTreeMap<String, PolyExpr>,
    pub(crate) domain: &'a CoeffDomain,
    pub(crate) control: &'a Control,
}

pub(crate) struct BranchLowerOutputs<'a> {
    pub(crate) equalities: &'a mut Vec<LoweredConstraint>,
    pub(crate) inequalities_le_zero: &'a mut Vec<LoweredConstraint>,
    pub(crate) invertibles: &'a mut Vec<LoweredConstraint>,
    pub(crate) missing_acc: &'a mut BTreeSet<SlotKey>,
}

pub(crate) fn lower_change_branches_tup(
    cfg: &DiscreteBranchLoopsCfg<'_>,
    ch: &IrChange,
    ti: usize,
    tup: &BTreeMap<String, String>,
    included_goals: Option<&BTreeSet<usize>>,
    out: &mut BranchLowerOutputs<'_>,
) -> Option<SolveLowerOutcome> {
    let sctx = BranchSpecCtx {
        ir: cfg.ir,
        snap_id: cfg.snap_id,
        snap: cfg.snap,
        module_name: &ch.module,
        entity_params: cfg.entity_params,
        numeric_search_vars: cfg.numeric_search_vars,
        mutable_type_fields: cfg.numeric_mutable_fields,
        separate_pre_post: true,
        domain: cfg.domain,
        control: cfg.control,
    };
    for (gi, gexpr) in ch.goal_exprs.iter().enumerate() {
        if included_goals.is_some_and(|set| !set.contains(&gi)) {
            continue;
        }
        let lp = format!("goal_{gi}_t{ti}");
        let bargs = BranchFormulaLowerArgs {
            sctx: &sctx,
            branches: cfg.branches,
            branch_post_maps: cfg.branch_post_maps,
            single_inds: cfg.single_inds,
            tup,
            arg_vars: cfg.arg_vars,
            label_prefix: &lp,
            locs: &[],
        };
        if let Some(early) = lower_formula_across_branches(
            gexpr,
            &bargs,
            out.equalities,
            out.inequalities_le_zero,
            out.invertibles,
            out.missing_acc,
        ) {
            return Some(early);
        }
    }
    for (ii, iexpr) in ch.invertible_exprs.iter().enumerate() {
        let lp = format!("invertible_{ii}_t{ti}");
        let bargs = BranchFormulaLowerArgs {
            sctx: &sctx,
            branches: cfg.branches,
            branch_post_maps: cfg.branch_post_maps,
            single_inds: cfg.single_inds,
            tup,
            arg_vars: cfg.arg_vars,
            label_prefix: &lp,
            locs: &[],
        };
        match lower_poly_expr_across_branches(
            iexpr,
            &bargs,
            true,
            "invertible clause",
            out.missing_acc,
        ) {
            Ok(poly) => out.invertibles.push(LoweredConstraint {
                label: lp,
                poly,
                strict: false,
                locations: Vec::new(),
            }),
            Err(early) => return Some(early),
        }
    }
    None
}

pub(crate) fn lower_invariant_branches_tup(
    cfg: &DiscreteBranchLoopsCfg<'_>,
    inv: &IrInvariant,
    label_prefix: &str,
    locs: &[SourceLocation],
    tup: &BTreeMap<String, String>,
    out: &mut BranchLowerOutputs<'_>,
) -> Option<SolveLowerOutcome> {
    let sctx = BranchSpecCtx {
        ir: cfg.ir,
        snap_id: cfg.snap_id,
        snap: cfg.snap,
        module_name: &inv.module,
        entity_params: &inv.entity_params,
        numeric_search_vars: cfg.numeric_search_vars,
        mutable_type_fields: cfg.numeric_mutable_fields,
        separate_pre_post: false,
        domain: cfg.domain,
        control: cfg.control,
    };
    let bargs = BranchFormulaLowerArgs {
        sctx: &sctx,
        branches: cfg.branches,
        branch_post_maps: cfg.branch_post_maps,
        single_inds: cfg.single_inds,
        tup,
        arg_vars: cfg.arg_vars,
        label_prefix,
        locs,
    };
    lower_formula_across_branches(
        &inv.body,
        &bargs,
        out.equalities,
        out.inequalities_le_zero,
        out.invertibles,
        out.missing_acc,
    )
}

pub(crate) fn lower_fixed_view_branches_tup(
    cfg: &DiscreteBranchLoopsCfg<'_>,
    fv: &IrView,
    ti: usize,
    tup: &BTreeMap<String, String>,
    pre_env: &PolyLowerEnv<'_>,
    equalities: &mut Vec<LoweredConstraint>,
    missing_acc: &mut BTreeSet<SlotKey>,
) -> Option<SolveLowerOutcome> {
    let sctx = BranchSpecCtx {
        ir: cfg.ir,
        snap_id: cfg.snap_id,
        snap: cfg.snap,
        module_name: &fv.module,
        entity_params: &fv.params,
        numeric_search_vars: cfg.numeric_search_vars,
        mutable_type_fields: cfg.numeric_mutable_fields,
        separate_pre_post: false,
        domain: cfg.domain,
        control: cfg.control,
    };
    let label = format!("fix_view_{}_t{ti}", fv.qname);
    let bargs = BranchFormulaLowerArgs {
        sctx: &sctx,
        branches: cfg.branches,
        branch_post_maps: cfg.branch_post_maps,
        single_inds: cfg.single_inds,
        tup,
        arg_vars: cfg.arg_vars,
        label_prefix: &label,
        locs: &[],
    };
    let ctx_lbl = format!("fixed view `{}`", fv.qname);
    let p_post =
        match lower_poly_expr_across_branches(&fv.body, &bargs, true, &ctx_lbl, missing_acc) {
            Ok(p) => p,
            Err(early) => return Some(early),
        };
    let p_pre = match expr_to_poly(&fv.body, pre_env, 0) {
        Ok(p) => p,
        Err(e) => {
            return Some(poly_err_to_solve_outcome(
                &e,
                Some(cfg.snap_id),
                Some(format!("fixed view `{}`: {}", fv.qname, e.message())),
                Vec::new(),
            ));
        }
    };
    let diff = PolyExpr::diff(p_post, p_pre);
    collect_poly_missing(cfg.snap_id, &diff, missing_acc);
    equalities.push(LoweredConstraint {
        label,
        poly: diff,
        strict: false,
        locations: Vec::new(),
    });
    None
}

pub(crate) struct AllowBranchCtx<'a> {
    pub(crate) sctx: &'a BranchSpecCtx<'a>,
    pub(crate) branches: &'a [DiscreteBranch],
    pub(crate) single_inds: Option<&'a [String]>,
    pub(crate) tup: &'a BTreeMap<String, String>,
    pub(crate) pre_env: &'a PolyLowerEnv<'a>,
}

/// 数値型 `allow` スロット式を各直交冪等枝で特殊化・多項式化し、枝別式と線形化式の対を返す。
pub(crate) fn lower_allow_value_across_branches(
    value: &TypedExpr,
    ctx: &AllowBranchCtx<'_>,
    allow_label: &str,
    slot_locs: Vec<SourceLocation>,
    missing_acc: &mut BTreeSet<SlotKey>,
) -> Result<(PolyExpr, Vec<PolyExpr>), SolveLowerOutcome> {
    let sctx = ctx.sctx;
    let mut bpolys = Vec::with_capacity(ctx.branches.len());
    for br in ctx.branches {
        let local_env = build_discrete_eval_env(sctx.snap_id, ctx.tup, &br.assignments);
        let spec_val = specialize_expr_for_discrete(value, sctx, br, &local_env, 0)?;
        match expr_to_poly(&spec_val, ctx.pre_env, 0) {
            Ok(p) => {
                collect_poly_missing(sctx.snap_id, &p, missing_acc);
                bpolys.push(p);
            }
            Err(e) => {
                return Err(poly_err_to_solve_outcome(
                    &e,
                    Some(sctx.snap_id),
                    Some(format!("allow `{allow_label}`: {}", e.message())),
                    slot_locs,
                ));
            }
        }
    }
    let lin = linearize_branch_polys_weighted(ctx.branches, &bpolys, ctx.single_inds, sctx.domain);
    Ok((lin, bpolys))
}

/// 論理式を各直交冪等枝で特殊化・低下し、等式・不等式・可逆制約それぞれを定理 4.3 の冪等結合式へ統合する。
pub(crate) fn lower_formula_across_branches(
    expr: &TypedExpr,
    args: &BranchFormulaLowerArgs<'_>,
    equalities: &mut Vec<LoweredConstraint>,
    inequalities_le_zero: &mut Vec<LoweredConstraint>,
    invertibles: &mut Vec<LoweredConstraint>,
    missing_acc: &mut BTreeSet<SlotKey>,
) -> Option<SolveLowerOutcome> {
    let sctx = args.sctx;
    let mut br_eqs = Vec::with_capacity(args.branches.len());
    let mut br_ineqs = Vec::with_capacity(args.branches.len());
    let mut br_invs = Vec::with_capacity(args.branches.len());

    for (bi, br) in args.branches.iter().enumerate() {
        let local_env = build_discrete_eval_env(sctx.snap_id, args.tup, &br.assignments);
        let spec_expr = match specialize_expr_for_discrete(expr, sctx, br, &local_env, 0) {
            Ok(e) => e,
            Err(early) => return Some(early),
        };
        let bmap = &args.branch_post_maps[bi];
        let poly_env = build_tuple_poly_env(TupleEnvArgs {
            ir: sctx.ir,
            snap_id: sctx.snap_id,
            snap: sctx.snap,
            domain: sctx.domain,
            tup: args.tup,
            arg_vars: args.arg_vars,
            post_overrides: bmap,
            separate_pre_post: sctx.separate_pre_post,
        });
        let mut one_eq = Vec::new();
        let mut one_ineq = Vec::new();
        let mut one_inv = Vec::new();
        let mut acc = FormulaLowerAcc {
            ir: sctx.ir,
            snap_id: sctx.snap_id,
            snap: sctx.snap,
            module_name: sctx.module_name,
            domain: sctx.domain,
            label_prefix: &format!("{}_b{bi}", args.label_prefix),
            locs: args.locs.to_vec(),
            entity_params: sctx.entity_params,
            search_vars: sctx.numeric_search_vars,
            mutable_type_fields: sctx.mutable_type_fields,
            tup: args.tup,
            post_overrides: bmap,
            separate_pre_post: sctx.separate_pre_post,
            allow_inequalities: true,
            collector: None,
            equalities: &mut one_eq,
            inequalities_le_zero: &mut one_ineq,
            invertibles: Some(&mut one_inv),
            fixed_locals: BTreeMap::new(),
            missing_acc,
        };
        if let Some(early) =
            lower_constraint_formula(&spec_expr, &poly_env, &mut acc, sctx.control, 0)
        {
            return Some(early);
        }
        br_eqs.push(one_eq);
        br_ineqs.push(one_ineq);
        br_invs.push(one_inv);
    }

    equalities.extend(linearize_branch_constraints(
        args.branches,
        &br_eqs,
        args.single_inds,
        &format!("{}_eq", args.label_prefix),
        sctx.domain,
    ));
    inequalities_le_zero.extend(linearize_branch_constraints(
        args.branches,
        &br_ineqs,
        args.single_inds,
        &format!("{}_ineq", args.label_prefix),
        sctx.domain,
    ));
    invertibles.extend(crate::solve::coalgebra_lower::linearize_branch_invertibles(
        args.branches,
        &br_invs,
        args.single_inds,
        &format!("{}_inv", args.label_prefix),
        sctx.domain,
    ));
    None
}

/// 数値式を各直交冪等枝で特殊化・多項式化し、重み付き和 `sum_b weight_b * P_b` を返す。
pub(crate) fn lower_poly_expr_across_branches(
    expr: &TypedExpr,
    args: &BranchFormulaLowerArgs<'_>,
    use_post_overrides: bool,
    err_ctx: &str,
    missing_acc: &mut BTreeSet<SlotKey>,
) -> Result<PolyExpr, SolveLowerOutcome> {
    let sctx = args.sctx;
    let empty_map = BTreeMap::new();
    let mut bpolys = Vec::with_capacity(args.branches.len());
    for (bi, br) in args.branches.iter().enumerate() {
        let local_env = build_discrete_eval_env(sctx.snap_id, args.tup, &br.assignments);
        let spec_expr = specialize_expr_for_discrete(expr, sctx, br, &local_env, 0)?;
        let ov = if use_post_overrides {
            &args.branch_post_maps[bi]
        } else {
            &empty_map
        };
        let env = build_tuple_poly_env(TupleEnvArgs {
            ir: sctx.ir,
            snap_id: sctx.snap_id,
            snap: sctx.snap,
            domain: sctx.domain,
            tup: args.tup,
            arg_vars: args.arg_vars,
            post_overrides: ov,
            separate_pre_post: sctx.separate_pre_post,
        });
        let poly = expr_to_poly(&spec_expr, &env, 0).map_err(|e| {
            poly_err_to_solve_outcome(
                &e,
                Some(sctx.snap_id),
                Some(format!("{err_ctx}: {}", e.message())),
                args.locs.to_vec(),
            )
        })?;
        collect_poly_missing(sctx.snap_id, &poly, missing_acc);
        bpolys.push(poly);
    }
    Ok(linearize_branch_polys_weighted(
        args.branches,
        &bpolys,
        args.single_inds,
        sctx.domain,
    ))
}

/// 1つの直交冪等枝上で `If` / `Match` / 離散変数・離散 `FieldAccess` を特殊化し、純数値式を得る。
pub(crate) fn specialize_expr_for_discrete(
    expr: &TypedExpr,
    sctx: &BranchSpecCtx<'_>,
    br: &DiscreteBranch,
    local_env: &BTreeMap<String, EvalVal>,
    depth: usize,
) -> Result<TypedExpr, SolveLowerOutcome> {
    if depth > 64 {
        return Err(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: "discrete specialization depth exceeded".to_owned(),
            missing_slots: BTreeSet::new(),
            locations: Vec::new(),
        });
    }
    if let Err(sig) = sctx.control.checkpoint(Checkpoint::Expression) {
        return Err(SolveLowerOutcome::Interrupted {
            signal: sig,
            detail: "discrete specialization cancelled".to_owned(),
        });
    }

    let scan_ctx = MutableScanCtx {
        ir: sctx.ir,
        module_name: sctx.module_name,
        using_schemas: &sctx.snap.using_schemas,
        entity_params: sctx.entity_params,
        search_vars: sctx.numeric_search_vars,
        mutable_type_fields: sctx.mutable_type_fields,
    };
    let touches_num = expr_touches_mutable_or_search(expr, &scan_ctx);
    if !touches_num && let Some(folded) = try_fold_discrete_eval(expr, sctx, br, local_env)? {
        return Ok(folded);
    }

    let wrap = |kind: TypedExprKind| TypedExpr {
        kind,
        ty: expr.ty.clone(),
    };
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let bval = eval_bool_guard(cond, sctx, br, local_env)?;
            let chosen = if bval { then_branch } else { else_branch };
            specialize_expr_for_discrete(chosen, sctx, br, local_env, depth + 1)
        }
        TypedExprKind::Match { scrutinee, arms } => {
            let sval = eval_concrete_discrete(scrutinee, sctx, br, local_env)?;
            for arm in arms {
                let mut next_env = local_env.clone();
                if match_typed_pattern(&arm.pattern, &sval, &mut next_env) {
                    return specialize_expr_for_discrete(&arm.body, sctx, br, &next_env, depth + 1);
                }
            }
            Err(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: "non-exhaustive match during discrete branch specialization".to_owned(),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            })
        }
        TypedExprKind::Var(name) => {
            if let Some(EvalVal::Known(val)) = local_env.get(name)
                && let Some(lit_expr) = ir_value_to_typed_expr(sctx.ir, val, &expr.ty)
            {
                return Ok(lit_expr);
            }
            Ok(expr.clone())
        }
        TypedExprKind::Let { name, value, body } => {
            let sv = specialize_expr_for_discrete(value, sctx, br, local_env, depth + 1)?;
            if !expr_touches_mutable_or_search(&sv, &scan_ctx)
                && let Some(folded) = try_fold_discrete_eval(&sv, sctx, br, local_env)?
                && let Some(EvalVal::Known(val)) = try_eval_raw(&folded, sctx, br, local_env)?
            {
                let mut next_env = local_env.clone();
                next_env.insert(name.clone(), EvalVal::Known(val));
                return specialize_expr_for_discrete(body, sctx, br, &next_env, depth + 1);
            }
            let sb = specialize_expr_for_discrete(body, sctx, br, local_env, depth + 1)?;
            Ok(wrap(TypedExprKind::Let {
                name: name.clone(),
                value: Box::new(sv),
                body: Box::new(sb),
            }))
        }
        TypedExprKind::Binary {
            op: op @ (BinaryOp::And | BinaryOp::Or | BinaryOp::Implies),
            lhs,
            rhs,
        } => specialize_kleene_binary(*op, (lhs, rhs), sctx, br, local_env, &scan_ctx, depth),
        TypedExprKind::Binary { op, lhs, rhs } => {
            let sl = specialize_expr_for_discrete(lhs, sctx, br, local_env, depth + 1)?;
            let sr = specialize_expr_for_discrete(rhs, sctx, br, local_env, depth + 1)?;
            Ok(wrap(TypedExprKind::Binary {
                op: *op,
                lhs: Box::new(sl),
                rhs: Box::new(sr),
            }))
        }
        TypedExprKind::Unary { op, expr: inner } => {
            let si = specialize_expr_for_discrete(inner, sctx, br, local_env, depth + 1)?;
            if *op == UnaryOp::Not {
                return Ok(negate_bool_expr(si));
            }
            Ok(wrap(TypedExprKind::Unary {
                op: *op,
                expr: Box::new(si),
            }))
        }
        TypedExprKind::Pow { base, exp } => {
            let sb = specialize_expr_for_discrete(base, sctx, br, local_env, depth + 1)?;
            Ok(wrap(TypedExprKind::Pow {
                base: Box::new(sb),
                exp: *exp,
            }))
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            let mut sargs = Vec::with_capacity(args.len());
            for a in args {
                sargs.push(specialize_expr_for_discrete(
                    a,
                    sctx,
                    br,
                    local_env,
                    depth + 1,
                )?);
            }
            Ok(wrap(TypedExprKind::ViewCall {
                view_qname: view_qname.clone(),
                args: sargs,
            }))
        }
        _ => Ok(expr.clone()),
    }
}

struct KleeneOpSpec {
    lhs_absorb: bool,
    lhs_short: bool,
    rhs_absorb: bool,
    rhs_short: bool,
    rhs_nonabsorb_elides_op: bool,
}

fn kleene_op_spec(op: BinaryOp) -> KleeneOpSpec {
    match op {
        BinaryOp::And => KleeneOpSpec {
            lhs_absorb: false,
            lhs_short: false,
            rhs_absorb: false,
            rhs_short: false,
            rhs_nonabsorb_elides_op: true,
        },
        BinaryOp::Or => KleeneOpSpec {
            lhs_absorb: true,
            lhs_short: true,
            rhs_absorb: true,
            rhs_short: true,
            rhs_nonabsorb_elides_op: true,
        },
        BinaryOp::Implies => KleeneOpSpec {
            lhs_absorb: false,
            lhs_short: true,
            rhs_absorb: true,
            rhs_short: true,
            rhs_nonabsorb_elides_op: false,
        },
        _ => unreachable!("specialize_kleene_binary called with non-Kleene op {op:?}"),
    }
}

fn bool_typed_expr(b: bool) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::Bool(b),
        ty: ResolvedType::Bool,
    }
}

fn negate_bool_expr(e: TypedExpr) -> TypedExpr {
    match e.kind {
        TypedExprKind::Bool(b) => bool_typed_expr(!b),
        TypedExprKind::Unary {
            op: UnaryOp::Not,
            expr,
        } => *expr,
        TypedExprKind::Binary {
            op: BinaryOp::Eq,
            lhs,
            rhs,
        } => TypedExpr {
            kind: TypedExprKind::Binary {
                op: BinaryOp::NotEq,
                lhs,
                rhs,
            },
            ty: ResolvedType::Bool,
        },
        TypedExprKind::Binary {
            op: BinaryOp::NotEq,
            lhs,
            rhs,
        } => TypedExpr {
            kind: TypedExprKind::Binary {
                op: BinaryOp::Eq,
                lhs,
                rhs,
            },
            ty: ResolvedType::Bool,
        },
        other => TypedExpr {
            kind: TypedExprKind::Unary {
                op: UnaryOp::Not,
                expr: Box::new(TypedExpr {
                    kind: other,
                    ty: e.ty,
                }),
            },
            ty: ResolvedType::Bool,
        },
    }
}

fn eval_or_specialize_bool_side(
    expr: &TypedExpr,
    is_discrete: bool,
    sctx: &BranchSpecCtx<'_>,
    br: &DiscreteBranch,
    local_env: &BTreeMap<String, EvalVal>,
    depth: usize,
) -> Result<TypedExpr, SolveLowerOutcome> {
    if is_discrete {
        eval_bool_guard(expr, sctx, br, local_env).map(bool_typed_expr)
    } else {
        specialize_expr_for_discrete(expr, sctx, br, local_env, depth + 1)
    }
}

fn specialize_kleene_binary(
    op: BinaryOp,
    (lhs, rhs): (&TypedExpr, &TypedExpr),
    sctx: &BranchSpecCtx<'_>,
    br: &DiscreteBranch,
    local_env: &BTreeMap<String, EvalVal>,
    scan_ctx: &MutableScanCtx<'_>,
    depth: usize,
) -> Result<TypedExpr, SolveLowerOutcome> {
    let spec = kleene_op_spec(op);
    let lhs_discrete = !expr_touches_mutable_or_search(lhs, scan_ctx);
    let rhs_discrete = !expr_touches_mutable_or_search(rhs, scan_ctx);
    match eval_or_specialize_bool_side(lhs, lhs_discrete, sctx, br, local_env, depth) {
        Ok(TypedExpr {
            kind: TypedExprKind::Bool(b),
            ..
        }) => {
            if b == spec.lhs_absorb {
                Ok(bool_typed_expr(spec.lhs_short))
            } else {
                specialize_expr_for_discrete(rhs, sctx, br, local_env, depth + 1)
            }
        }
        Err(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            mut missing_slots,
            detail,
            locations,
            ..
        }) => match eval_or_specialize_bool_side(rhs, rhs_discrete, sctx, br, local_env, depth) {
            Ok(TypedExpr {
                kind: TypedExprKind::Bool(rb),
                ..
            }) if rb == spec.rhs_absorb => Ok(bool_typed_expr(spec.rhs_short)),
            Ok(_) => Err(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                limit_info: None,
                detail,
                missing_slots,
                locations,
            }),
            Err(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                missing_slots: rhs_slots,
                ..
            }) => {
                missing_slots.extend(rhs_slots);
                Err(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::UnobservedDependency,
                    limit_info: None,
                    detail,
                    missing_slots,
                    locations,
                })
            }
            Err(rhs_err) => Err(rhs_err),
        },
        Err(e) => Err(e),
        Ok(sl) => {
            match eval_or_specialize_bool_side(rhs, rhs_discrete, sctx, br, local_env, depth)? {
                TypedExpr {
                    kind: TypedExprKind::Bool(rb),
                    ..
                } => {
                    if rb == spec.rhs_absorb {
                        Ok(bool_typed_expr(spec.rhs_short))
                    } else if spec.rhs_nonabsorb_elides_op {
                        Ok(sl)
                    } else {
                        Ok(negate_bool_expr(sl))
                    }
                }
                sr => Ok(TypedExpr {
                    kind: TypedExprKind::Binary {
                        op,
                        lhs: Box::new(sl),
                        rhs: Box::new(sr),
                    },
                    ty: ResolvedType::Bool,
                }),
            }
        }
    }
}

fn try_eval_raw(
    expr: &TypedExpr,
    sctx: &BranchSpecCtx<'_>,
    br: &DiscreteBranch,
    local_env: &BTreeMap<String, EvalVal>,
) -> Result<Option<EvalVal>, SolveLowerOutcome> {
    let (overlay, post_overlay) = if sctx.separate_pre_post {
        (None, Some(&br.post_overlay))
    } else {
        (Some(&br.post_overlay), None)
    };
    let ectx = EvalCtx {
        ir: sctx.ir,
        snapshot_id: sctx.snap_id,
        overlay,
        post_overlay,
        control: Some(sctx.control),
        excluded_subjects: None,
    };
    let mut trace = EvalTrace::default();
    match eval_expr(&ectx, expr, local_env, &mut trace, 0) {
        Ok(v) => Ok(Some(v)),
        Err(EvalError::Interrupted { signal, detail }) => {
            Err(SolveLowerOutcome::Interrupted { signal, detail })
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => Err(SolveLowerOutcome::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            locations: Vec::new(),
        }),
        Err(
            EvalError::Invalid(_)
            | EvalError::Usage(_)
            | EvalError::AmbiguousDefaultSnapshot(_)
            | EvalError::Ir(_),
        ) => Ok(None),
    }
}

fn try_fold_discrete_eval(
    expr: &TypedExpr,
    sctx: &BranchSpecCtx<'_>,
    br: &DiscreteBranch,
    local_env: &BTreeMap<String, EvalVal>,
) -> Result<Option<TypedExpr>, SolveLowerOutcome> {
    match try_eval_raw(expr, sctx, br, local_env)? {
        Some(EvalVal::Known(v)) => Ok(ir_value_to_typed_expr(sctx.ir, &v, &expr.ty)),
        Some(EvalVal::Unknown { missing_slots }) => Err(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            limit_info: None,
            detail: "discrete expression depends on unobserved slot(s)".to_owned(),
            missing_slots,
            locations: Vec::new(),
        }),
        None => Ok(None),
    }
}

fn eval_concrete_discrete(
    expr: &TypedExpr,
    sctx: &BranchSpecCtx<'_>,
    br: &DiscreteBranch,
    local_env: &BTreeMap<String, EvalVal>,
) -> Result<IrValue, SolveLowerOutcome> {
    let (overlay, post_overlay) = if sctx.separate_pre_post {
        (None, Some(&br.post_overlay))
    } else {
        (Some(&br.post_overlay), None)
    };
    let ectx = EvalCtx {
        ir: sctx.ir,
        snapshot_id: sctx.snap_id,
        overlay,
        post_overlay,
        control: Some(sctx.control),
        excluded_subjects: None,
    };
    let mut trace = EvalTrace::default();
    match eval_expr(&ectx, expr, local_env, &mut trace, 0) {
        Ok(EvalVal::Known(v)) => Ok(v),
        Ok(EvalVal::Unknown { missing_slots }) => Err(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            limit_info: None,
            detail: "branch condition depends on unobserved slot(s)".to_owned(),
            missing_slots,
            locations: Vec::new(),
        }),
        Err(EvalError::Interrupted { signal, detail }) => {
            Err(SolveLowerOutcome::Interrupted { signal, detail })
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => Err(SolveLowerOutcome::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            locations: Vec::new(),
        }),
        Err(e) => Err(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!("branch condition evaluation failed: {e}"),
            missing_slots: BTreeSet::new(),
            locations: Vec::new(),
        }),
    }
}

fn eval_bool_guard(
    expr: &TypedExpr,
    sctx: &BranchSpecCtx<'_>,
    br: &DiscreteBranch,
    local_env: &BTreeMap<String, EvalVal>,
) -> Result<bool, SolveLowerOutcome> {
    match eval_concrete_discrete(expr, sctx, br, local_env)? {
        IrValue::Bool(b) => Ok(b),
        other => Err(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!("expected boolean guard, got `{}`", format_ir_value(&other)),
            missing_slots: BTreeSet::new(),
            locations: Vec::new(),
        }),
    }
}

fn match_typed_pattern(
    pat: &TypedPattern,
    val: &IrValue,
    env: &mut BTreeMap<String, EvalVal>,
) -> bool {
    match (&pat.kind, val) {
        (TypedPatternKind::Wildcard, _) => true,
        (TypedPatternKind::Unit, IrValue::Unit) => true,
        (TypedPatternKind::Bool(a), IrValue::Bool(b)) => a == b,
        (TypedPatternKind::String(a), IrValue::Str(b)) => a == b,
        (TypedPatternKind::Int(a), IrValue::Int(b)) => a == b,
        (TypedPatternKind::Rat { num, den }, IrValue::Rat(r)) => {
            IrRat::try_new(num.clone(), den.clone()).is_some_and(|lit| lit == *r)
        }
        (
            TypedPatternKind::Fp { value, modulus },
            IrValue::Fp {
                value: vv,
                modulus: vm,
            },
        ) => {
            modulus == vm && {
                let m = BigInt::from(modulus.clone());
                value.mod_floor(&m) == vv.mod_floor(&m)
            }
        }
        (TypedPatternKind::None, IrValue::None) => true,
        (TypedPatternKind::Some(ip), IrValue::Some(iv)) => match_typed_pattern(ip, iv, env),
        (TypedPatternKind::Tuple(ps), IrValue::Tuple(vs)) if ps.len() == vs.len() => ps
            .iter()
            .zip(vs)
            .all(|(p, v)| match_typed_pattern(p, v, env)),
        (
            TypedPatternKind::Ctor {
                ctor_qname, args, ..
            },
            IrValue::Ctor { path, args: vargs },
        ) if path == ctor_qname && args.len() == vargs.len() => args
            .iter()
            .zip(vargs)
            .all(|(p, v)| match_typed_pattern(p, v, env)),
        (TypedPatternKind::Var(name), v) => {
            env.insert(name.clone(), EvalVal::Known(v.clone()));
            true
        }
        _ => false,
    }
}

pub(crate) fn ir_value_to_typed_expr(
    ir: &UnifiedIr,
    val: &IrValue,
    ty: &ResolvedType,
) -> Option<TypedExpr> {
    let kind = match val {
        IrValue::Unit => TypedExprKind::Unit,
        IrValue::Bool(b) => TypedExprKind::Bool(*b),
        IrValue::Str(s) => TypedExprKind::String(s.clone()),
        IrValue::Int(n) => TypedExprKind::Int(n.clone()),
        IrValue::Rat(r) => TypedExprKind::Rat {
            num: r.num().clone(),
            den: r.den().clone(),
        },
        IrValue::Fp { value, modulus } => TypedExprKind::Fp {
            value: value.clone(),
            modulus: modulus.clone(),
        },
        IrValue::None => TypedExprKind::None,
        IrValue::Some(inner) => {
            let ResolvedType::Option(inner_ty) = ty else {
                return None;
            };
            let te = ir_value_to_typed_expr(ir, inner, inner_ty)?;
            TypedExprKind::Some(Box::new(te))
        }
        IrValue::Tuple(vs) => {
            let ResolvedType::Tuple(ts) = ty else {
                return None;
            };
            if vs.len() != ts.len() {
                return None;
            }
            let items = vs
                .iter()
                .zip(ts.iter())
                .map(|(v, t)| ir_value_to_typed_expr(ir, v, t))
                .collect::<Option<Vec<_>>>()?;
            TypedExprKind::Tuple(items)
        }
        IrValue::Ctor { path, args } => {
            let ResolvedType::Data(dq) = ty else {
                return None;
            };
            let dt = ir.object_model.data_types.get(dq)?;
            let ctor = dt
                .ctors
                .iter()
                .find(|c| (c.qname == *path || c.name == *path) && c.args.len() == args.len())?;
            let targs = args
                .iter()
                .zip(ctor.args.iter())
                .map(|(a, aty)| ir_value_to_typed_expr(ir, a, aty))
                .collect::<Option<Vec<_>>>()?;
            TypedExprKind::Ctor {
                data_qname: dq.clone(),
                ctor_qname: ctor.qname.clone(),
                ctor_short: ctor.name.clone(),
                args: targs,
            }
        }
        _ => return None,
    };
    Some(TypedExpr {
        kind,
        ty: ty.clone(),
    })
}
