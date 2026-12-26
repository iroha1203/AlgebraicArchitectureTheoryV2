//! `solve` における有限離散・連続ハイブリッド問題（第4章 定理 4.3 複製余代数直交冪等元エンコーディング）の指標変数構築・枝線形化・復元。

use crate::solve::lower::{LoweredConstraint, LoweredSolveProblem, SolveLowerOutcome};
use archsig_common::control::Control;
use archsig_eval::{
    EvalCtx, EvalError, EvalTrace, EvalVal, enumerate_domain_values, eval_expr, format_ir_value,
};
use archsig_ir::{
    IrError, IrValue, ResourceLimitInfo, SnapshotOverlay, SourceLocation, TypedExpr,
    UndeterminedCode, UnifiedIr,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::{
    IdempotentChoiceSpec, build_idempotent_constraints_polyexpr, linearize_branch_polyexpr,
    unique_indicator_names, verify_idempotent_point,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_traits::One;
use std::collections::{BTreeMap, BTreeSet};

/// 有限離散探索変数（`Bool` / 有限 `data` / `Unit`）の直交冪等指示変数メタデータ。
#[derive(Clone, Debug)]
pub struct DiscreteParamMeta {
    pub param_name: String,
    pub variants: Vec<IrValue>,
    pub indicator_vars: Vec<String>,
}

/// 離散型 `allow` スロットにおける各直交冪等枝の事後値テーブル。
#[derive(Clone, Debug)]
pub struct DiscreteSlotPost {
    pub branch_values: Vec<IrValue>,
}

/// 複製余代数の1つの直交冪等枝（各離散変数の具体割当と積重み多項式）。
#[derive(Clone, Debug)]
pub struct DiscreteBranch {
    pub assignments: BTreeMap<String, IrValue>,
    pub active_indices: Vec<usize>,
    pub weight: PolyExpr,
    pub post_overlay: SnapshotOverlay,
}

/// 指標変数割当から逆算された離散パラメータ復元結果。
#[derive(Clone, Debug)]
pub struct ReconstructedDiscrete {
    pub values: BTreeMap<String, IrValue>,
    pub active_combo_idx: usize,
    pub indicator_vars: BTreeSet<String>,
}

pub(crate) fn is_discrete_finite_ty(ty: &ResolvedType, ir: &UnifiedIr) -> bool {
    is_discrete_finite_ty_depth(ty, ir, 0)
}

fn is_discrete_finite_ty_depth(ty: &ResolvedType, ir: &UnifiedIr, depth: usize) -> bool {
    if depth >= 32 {
        return false;
    }
    match ty {
        ResolvedType::Unit | ResolvedType::Bool => true,
        ResolvedType::Data(dq) => ir
            .object_model
            .data_types
            .get(dq)
            .is_some_and(|dt| dt.is_finite),
        ResolvedType::Option(inner) => is_discrete_finite_ty_depth(inner, ir, depth + 1),
        ResolvedType::Tuple(ts) => ts
            .iter()
            .all(|t| is_discrete_finite_ty_depth(t, ir, depth + 1)),
        _ => false,
    }
}

pub(crate) struct DiscreteCollectOut {
    pub(crate) params: Vec<DiscreteParamMeta>,
    pub(crate) idempotent_eqs: Vec<LoweredConstraint>,
}

/// 有限離散パラメータの有限領域を列挙し、第4章 定理 4.3 の直交冪等制約を生成する。
pub(crate) fn collect_discrete_params(
    ir: &UnifiedIr,
    snap_id: &str,
    raw_discrete: &[(String, ResolvedType)],
    search_vars: &mut Vec<String>,
    existing_names: &mut BTreeSet<String>,
    domain: &CoeffDomain,
    control: &Control,
) -> Result<Result<DiscreteCollectOut, SolveLowerOutcome>, IrError> {
    if raw_discrete.is_empty() {
        return Ok(Ok(DiscreteCollectOut {
            params: Vec::new(),
            idempotent_eqs: Vec::new(),
        }));
    }

    let mut params = Vec::with_capacity(raw_discrete.len());
    let mut idempotent_eqs = Vec::new();
    let mut total_product = 1usize;

    for (idx, (pname, pty)) in raw_discrete.iter().enumerate() {
        let variants = match enumerate_domain_values(ir, snap_id, pty, Some(control)) {
            Ok(v) => v,
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(Err(SolveLowerOutcome::Interrupted { signal, detail }));
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
                ..
            }) => {
                return Ok(Err(SolveLowerOutcome::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                    locations: Vec::new(),
                }));
            }
            Err(other) => {
                return Ok(Err(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: other.to_string(),
                    missing_slots: BTreeSet::new(),
                    locations: Vec::new(),
                }));
            }
        };
        total_product = total_product.saturating_mul(variants.len());
        if variants.is_empty() {
            return Ok(Err(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!("discrete parameter `{pname}` has empty finite domain"),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            }));
        }
        if total_product > ir.limits.max_enum_points {
            return Ok(Err(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(ResourceLimitInfo::new(
                    "max_enum_points",
                    ir.limits.max_enum_points as u64,
                    total_product as u64,
                )),
                detail: format!(
                    "discrete parameter product {total_product} exceeds max_enum_points={}",
                    ir.limits.max_enum_points
                ),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            }));
        }
        let indicator_vars = unique_indicator_names(existing_names, idx, variants.len());
        for iv in &indicator_vars {
            existing_names.insert(iv.clone());
            search_vars.push(iv.clone());
        }
        let spec = IdempotentChoiceSpec {
            choice_name: pname.clone(),
            indicator_vars: indicator_vars.clone(),
        };
        for (ei, poly) in build_idempotent_constraints_polyexpr(&spec, domain)
            .into_iter()
            .enumerate()
        {
            idempotent_eqs.push(LoweredConstraint {
                label: format!("coalgebra_idem_{pname}_{ei}"),
                poly,
                strict: false,
                locations: Vec::new(),
            });
        }
        params.push(DiscreteParamMeta {
            param_name: pname.clone(),
            variants,
            indicator_vars,
        });
    }

    Ok(Ok(DiscreteCollectOut {
        params,
        idempotent_eqs,
    }))
}

/// 直交冪等元の全積分岐を構築する（空のときは空ベクタを返す）。
pub(crate) fn build_discrete_branches(
    params: &[DiscreteParamMeta],
    snap_id: &str,
    max_pts: usize,
) -> Result<Vec<DiscreteBranch>, SolveLowerOutcome> {
    if params.is_empty() {
        return Ok(Vec::new());
    }
    let mut branches = vec![DiscreteBranch {
        assignments: BTreeMap::new(),
        active_indices: Vec::new(),
        weight: PolyExpr::Const(ScalarLit::Z(BigInt::one())),
        post_overlay: SnapshotOverlay::for_snapshot(snap_id),
    }];

    for (d_idx, dp) in params.iter().enumerate() {
        let mut next = Vec::with_capacity(branches.len().saturating_mul(dp.variants.len()));
        let prod = branches.len().saturating_mul(dp.variants.len());
        if prod > max_pts {
            return Err(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(ResourceLimitInfo::new(
                    "max_enum_points",
                    max_pts as u64,
                    prod as u64,
                )),
                detail: format!("discrete branch count exceeds max_enum_points={max_pts}"),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            });
        }
        for b in &branches {
            for (v_idx, val) in dp.variants.iter().enumerate() {
                let mut nb = b.clone();
                nb.assignments.insert(dp.param_name.clone(), val.clone());
                nb.active_indices.push(v_idx);
                let ind_p = PolyExpr::param(&dp.indicator_vars[v_idx]);
                nb.weight = if d_idx == 0 {
                    ind_p
                } else {
                    PolyExpr::prod(nb.weight, ind_p)
                };
                next.push(nb);
            }
        }
        branches = next;
    }
    Ok(branches)
}

pub(crate) struct DiscreteSlotEvalCtx<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) snap_id: &'a str,
    pub(crate) tup: &'a BTreeMap<String, String>,
    pub(crate) control: &'a Control,
}

/// 離散型 `allow` スロットを各直交冪等枝で評価し、`post_overlay` へ反映する。
pub(crate) fn eval_discrete_slot_post(
    ctx: &DiscreteSlotEvalCtx<'_>,
    value: &TypedExpr,
    branches: &mut [DiscreteBranch],
    slot_key: &(String, String),
) -> Result<DiscreteSlotPost, SolveLowerOutcome> {
    let mut branch_values = Vec::with_capacity(branches.len());
    for br in branches.iter_mut() {
        let ectx = EvalCtx {
            ir: ctx.ir,
            snapshot_id: ctx.snap_id,
            overlay: None,
            post_overlay: Some(&br.post_overlay),
            control: Some(ctx.control),
            excluded_subjects: None,
        };
        let env = build_discrete_eval_env(ctx.snap_id, ctx.tup, &br.assignments);
        let mut trace = EvalTrace::default();
        match eval_expr(&ectx, value, &env, &mut trace, 0) {
            Ok(EvalVal::Known(v)) => {
                br.post_overlay.insert_known(slot_key.clone(), v.clone());
                branch_values.push(v);
            }
            Ok(EvalVal::Unknown { missing_slots }) => {
                return Err(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::UnobservedDependency,
                    limit_info: None,
                    detail: format!(
                        "discrete allow slot `{}.{}` depends on unobserved slot(s)",
                        slot_key.0, slot_key.1
                    ),
                    missing_slots,
                    locations: Vec::new(),
                });
            }
            Err(EvalError::Interrupted { signal, detail }) => {
                return Err(SolveLowerOutcome::Interrupted { signal, detail });
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
                ..
            }) => {
                return Err(SolveLowerOutcome::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                    locations: Vec::new(),
                });
            }
            Err(e) => {
                return Err(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!("discrete allow evaluation failed: {e}"),
                    missing_slots: BTreeSet::new(),
                    locations: Vec::new(),
                });
            }
        }
    }
    Ok(DiscreteSlotPost { branch_values })
}

pub(crate) fn build_discrete_eval_env(
    snap_id: &str,
    tup: &BTreeMap<String, String>,
    assignments: &BTreeMap<String, IrValue>,
) -> BTreeMap<String, EvalVal> {
    let mut env = BTreeMap::new();
    for (pn, sid) in tup {
        env.insert(
            pn.clone(),
            EvalVal::Known(IrValue::SubjectRef {
                snapshot: snap_id.to_owned(),
                subject: sid.clone(),
            }),
        );
    }
    for (dn, dv) in assignments {
        env.insert(dn.clone(), EvalVal::Known(dv.clone()));
    }
    env
}

/// 各枝の式リストを複製余代数直交冪等式 `sum_b weight_b * P_{b,m}` で線形化する。
pub(crate) fn linearize_branch_polys_weighted(
    branches: &[DiscreteBranch],
    branch_polys: &[PolyExpr],
    single_indicators: Option<&[String]>,
    domain: &CoeffDomain,
) -> PolyExpr {
    let zero_lit = ScalarLit::zero_for(domain).unwrap_or_else(|_| ScalarLit::int(0));
    if let Some(inds) = single_indicators
        && inds.len() == branch_polys.len()
    {
        return linearize_branch_polyexpr(inds, branch_polys, &zero_lit);
    }
    let mut acc: Option<PolyExpr> = None;
    for (br, poly) in branches.iter().zip(branch_polys) {
        let term = PolyExpr::prod(br.weight.clone(), poly.clone());
        acc = Some(match acc {
            None => term,
            Some(prev) => PolyExpr::sum(prev, term),
        });
    }
    acc.unwrap_or_else(|| PolyExpr::Const(zero_lit))
}

/// 枝ごとの制約群 `branch_lists[b][m]` を、直交冪等結合多項式列として統合する。
/// 狭義不等式（`strict == true`）と非狭義制約は分離し、狭義不等式の欠損枝は `-1 < 0` で自明充足パディングする。
pub(crate) fn linearize_branch_constraints(
    branches: &[DiscreteBranch],
    branch_lists: &[Vec<LoweredConstraint>],
    single_indicators: Option<&[String]>,
    label_prefix: &str,
    domain: &CoeffDomain,
) -> Vec<LoweredConstraint> {
    let mut non_strict_lists: Vec<Vec<&LoweredConstraint>> = Vec::with_capacity(branch_lists.len());
    let mut strict_lists: Vec<Vec<&LoweredConstraint>> = Vec::with_capacity(branch_lists.len());
    for list in branch_lists {
        non_strict_lists.push(list.iter().filter(|c| !c.strict).collect());
        strict_lists.push(list.iter().filter(|c| c.strict).collect());
    }
    let zero_poly =
        PolyExpr::Const(ScalarLit::zero_for(domain).unwrap_or_else(|_| ScalarLit::int(0)));
    let neg_one_lit = match domain {
        CoeffDomain::Z => ScalarLit::int(-1),
        CoeffDomain::Q => ScalarLit::rat(BigInt::from(-1), BigInt::from(1)).unwrap(),
        CoeffDomain::Fp(m) => ScalarLit::fp(BigInt::from(-1), m.clone()).unwrap(),
    };
    let neg_one_poly = PolyExpr::Const(neg_one_lit);

    let mut out = Vec::new();
    let max_ns = non_strict_lists.iter().map(Vec::len).max().unwrap_or(0);
    for m in 0..max_ns {
        let polys: Vec<PolyExpr> = non_strict_lists
            .iter()
            .map(|list| {
                list.get(m)
                    .map_or_else(|| zero_poly.clone(), |c| c.poly.clone())
            })
            .collect();
        let locs: Vec<SourceLocation> = non_strict_lists
            .iter()
            .find_map(|list| list.get(m).map(|c| c.locations.clone()))
            .unwrap_or_default();
        out.push(LoweredConstraint {
            label: format!("{label_prefix}_coalgebra_{m}"),
            poly: linearize_branch_polys_weighted(branches, &polys, single_indicators, domain),
            strict: false,
            locations: locs,
        });
    }
    let max_st = strict_lists.iter().map(Vec::len).max().unwrap_or(0);
    for m in 0..max_st {
        let polys: Vec<PolyExpr> = strict_lists
            .iter()
            .map(|list| {
                list.get(m)
                    .map_or_else(|| neg_one_poly.clone(), |c| c.poly.clone())
            })
            .collect();
        let locs: Vec<SourceLocation> = strict_lists
            .iter()
            .find_map(|list| list.get(m).map(|c| c.locations.clone()))
            .unwrap_or_default();
        out.push(LoweredConstraint {
            label: format!("{label_prefix}_strict_coalgebra_{m}"),
            poly: linearize_branch_polys_weighted(branches, &polys, single_indicators, domain),
            strict: true,
            locations: locs,
        });
    }
    out
}

/// 枝ごとの可逆制約（`!= 0`）を直交冪等結合する（欠損枝は `1 != 0` で自明充足パディング）。
pub(crate) fn linearize_branch_invertibles(
    branches: &[DiscreteBranch],
    branch_lists: &[Vec<LoweredConstraint>],
    single_indicators: Option<&[String]>,
    label_prefix: &str,
    domain: &CoeffDomain,
) -> Vec<LoweredConstraint> {
    let max_len = branch_lists.iter().map(Vec::len).max().unwrap_or(0);
    if max_len == 0 {
        return Vec::new();
    }
    let one_lit = match domain {
        CoeffDomain::Z => ScalarLit::int(1),
        CoeffDomain::Q => ScalarLit::rat(BigInt::from(1), BigInt::from(1)).unwrap(),
        CoeffDomain::Fp(m) => ScalarLit::fp(BigInt::from(1), m.clone()).unwrap(),
    };
    let one_poly = PolyExpr::Const(one_lit);
    let mut out = Vec::with_capacity(max_len);
    for m in 0..max_len {
        let polys: Vec<PolyExpr> = branch_lists
            .iter()
            .map(|list| {
                list.get(m)
                    .map_or_else(|| one_poly.clone(), |c| c.poly.clone())
            })
            .collect();
        let locs: Vec<SourceLocation> = branch_lists
            .iter()
            .find_map(|list| list.get(m).map(|c| c.locations.clone()))
            .unwrap_or_default();
        out.push(LoweredConstraint {
            label: format!("{label_prefix}_inv_coalgebra_{m}"),
            poly: linearize_branch_polys_weighted(branches, &polys, single_indicators, domain),
            strict: false,
            locations: locs,
        });
    }
    out
}

/// 解のパラメータ写像から直交冪等指標を検証し、離散パラメータ割当と枝番号を復元する。
pub(crate) fn reconstruct_discrete_assignments(
    prob: &LoweredSolveProblem,
    param_lits: &BTreeMap<String, ScalarLit>,
) -> Result<ReconstructedDiscrete, EvalError> {
    let mut values = BTreeMap::new();
    let mut indicator_vars = BTreeSet::new();
    let mut combo_idx = 0usize;

    for dp in &prob.discrete_params {
        let mut rats = Vec::with_capacity(dp.indicator_vars.len());
        for iv in &dp.indicator_vars {
            indicator_vars.insert(iv.clone());
            let lit = param_lits
                .get(iv)
                .ok_or_else(|| EvalError::invalid(format!("missing discrete indicator `{iv}`")))?;
            rats.push(lit.to_rat_lossless());
        }
        let active = verify_idempotent_point(&rats).ok_or_else(|| {
            EvalError::invalid(format!(
                "discrete indicator tuple for `{}` failed orthogonal idempotent verification",
                dp.param_name
            ))
        })?;
        let val = dp.variants.get(active).cloned().ok_or_else(|| {
            EvalError::invalid(format!("active variant index {active} out of bounds"))
        })?;
        combo_idx = combo_idx * dp.variants.len() + active;
        values.insert(dp.param_name.clone(), val);
    }

    Ok(ReconstructedDiscrete {
        values,
        active_combo_idx: combo_idx,
        indicator_vars,
    })
}

/// 候補表示用の離散パラメータ文字列表現を生成する。
pub(crate) fn format_discrete_param_assignments(
    reconstructed: &ReconstructedDiscrete,
) -> BTreeMap<String, String> {
    reconstructed
        .values
        .iter()
        .map(|(k, v)| (k.clone(), format_ir_value(v)))
        .collect()
}
