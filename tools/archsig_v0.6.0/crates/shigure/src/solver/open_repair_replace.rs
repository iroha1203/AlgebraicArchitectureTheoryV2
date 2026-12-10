//! AAT 第11章 §11.12 系 11.25・命題 11.10・定理 11.9・定理 11.12（共有境界固定の内部置換検証）。

use super::open_repair::{
    ReplaceOutcome, convert_lit, map_algebra_err, nonzero_rref_rows, push_clause_unique,
};
use super::open_repair_witness::{verify_strict_iso_witness, verify_subdivision_witness};
use crate::ShigureLimits;
use crate::algebra::artin::{AffineSolutionField, solve_affine_field};
use crate::algebra::syzygy::FieldCoeff;
use crate::control::check_cancelled;
use crate::ir::open_repair::{InternalReplaceSpec, OpenRepairLawSpec, OpenRepairScopeSpec};
use crate::ir::provenance::MathClause;
use crate::ir::result::open_repair::{
    BoundaryCounterexample, InternalReplaceDetail, PinningCounterexample, ScopeSharedRelationEntry,
};
use crate::ir::result::{ApplicabilityCheck, ReevalCheck, SilenceReason};
use crate::ir::term::{CoeffDomain, PolyExpr};
use crate::limits::ShigureLimitsExt;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub(super) struct AffineLinear<C> {
    pub(super) coeffs: Vec<C>,
    pub(super) constant: C,
}

fn collect_vars_in_expr(expr: &PolyExpr, out: &mut BTreeSet<String>) {
    let mut stack = vec![expr];
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    while let Some(node) = stack.pop() {
        if !seen.insert(node as *const PolyExpr as usize) {
            continue;
        }
        match node {
            PolyExpr::StateVar(v) | PolyExpr::ArgVar(v) | PolyExpr::ParamVar(v) => {
                out.insert(v.clone());
            }
            PolyExpr::Neg(a) => stack.push(a),
            PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) | PolyExpr::Mul(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            PolyExpr::Pow(a, exp) => {
                if *exp > 0 {
                    stack.push(a);
                }
            }
            PolyExpr::Const(_) | PolyExpr::Unobserved { .. } => {}
        }
    }
}

pub(super) fn extract_affine_linear<C: FieldCoeff>(
    expr: &PolyExpr,
    var_index: &BTreeMap<String, usize>,
    n_vars: usize,
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Option<AffineLinear<C>>, SilenceReason> {
    enum Frame<'a> {
        Visit(&'a PolyExpr),
        Memoize(usize),
        Neg,
        Add,
        Sub,
        Mul,
        Pow(u32),
    }

    let z = zero.zero_like();
    let mut work = vec![Frame::Visit(expr)];
    let mut vals: Vec<AffineLinear<C>> = Vec::new();
    let mut memo: std::collections::HashMap<usize, AffineLinear<C>> =
        std::collections::HashMap::new();

    while let Some(frame) = work.pop() {
        match frame {
            Frame::Visit(node) => match node {
                PolyExpr::Const(lit) => {
                    let c: C = convert_lit(lit, domain)?;
                    limits
                        .check_coeff(&c, "open_repair affine const")
                        .map_err(map_algebra_err)?;
                    vals.push(AffineLinear {
                        coeffs: vec![z.clone(); n_vars],
                        constant: c,
                    });
                }
                PolyExpr::StateVar(v) | PolyExpr::ArgVar(v) | PolyExpr::ParamVar(v) => {
                    let mut coeffs = vec![z.clone(); n_vars];
                    let Some(&idx) = var_index.get(v) else {
                        return Err(SilenceReason::ApplicabilityConditionNotMet {
                            condition: "closed_cover_law_dependency".to_owned(),
                            detail: format!("variable `{v}` is not in scope of local presentation"),
                        });
                    };
                    coeffs[idx] = zero.one_like();
                    vals.push(AffineLinear {
                        coeffs,
                        constant: z.clone(),
                    });
                }
                PolyExpr::Unobserved { slot, .. } => {
                    return Err(SilenceReason::UnobservedDependency {
                        slots: vec![slot.clone()],
                    });
                }
                PolyExpr::Neg(inner) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Neg);
                        work.push(Frame::Visit(inner));
                    }
                }
                PolyExpr::Add(l, r) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Add);
                        work.push(Frame::Visit(r));
                        work.push(Frame::Visit(l));
                    }
                }
                PolyExpr::Sub(l, r) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Sub);
                        work.push(Frame::Visit(r));
                        work.push(Frame::Visit(l));
                    }
                }
                PolyExpr::Mul(l, r) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Mul);
                        work.push(Frame::Visit(r));
                        work.push(Frame::Visit(l));
                    }
                }
                PolyExpr::Pow(base, exp) => {
                    if *exp == 0 {
                        vals.push(AffineLinear {
                            coeffs: vec![z.clone(); n_vars],
                            constant: zero.one_like(),
                        });
                    } else if *exp == 1 {
                        work.push(Frame::Visit(base));
                    } else {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(c) = memo.get(&ptr) {
                            vals.push(c.clone());
                        } else {
                            work.push(Frame::Memoize(ptr));
                            work.push(Frame::Pow(*exp));
                            work.push(Frame::Visit(base));
                        }
                    }
                }
            },
            Frame::Memoize(ptr) => {
                if let Some(top) = vals.last() {
                    memo.insert(ptr, top.clone());
                }
            }
            Frame::Neg => {
                let mut a = vals.pop().expect("open_repair neg");
                for x in &mut a.coeffs {
                    *x = x.neg_ref();
                }
                a.constant = a.constant.neg_ref();
                vals.push(a);
            }
            Frame::Add => {
                let b = vals.pop().expect("open_repair add rhs");
                let a = vals.pop().expect("open_repair add lhs");
                let coeffs: Vec<C> = a
                    .coeffs
                    .into_iter()
                    .zip(b.coeffs)
                    .map(|(x, y)| x.add_ref(&y))
                    .collect();
                for x in &coeffs {
                    limits
                        .check_coeff(x, "open_repair affine add")
                        .map_err(map_algebra_err)?;
                }
                let constant = a.constant.add_ref(&b.constant);
                limits
                    .check_coeff(&constant, "open_repair affine add")
                    .map_err(map_algebra_err)?;
                vals.push(AffineLinear { coeffs, constant });
            }
            Frame::Sub => {
                let b = vals.pop().expect("open_repair sub rhs");
                let a = vals.pop().expect("open_repair sub lhs");
                let coeffs: Vec<C> = a
                    .coeffs
                    .into_iter()
                    .zip(b.coeffs)
                    .map(|(x, y)| x.sub_ref(&y))
                    .collect();
                for x in &coeffs {
                    limits
                        .check_coeff(x, "open_repair affine sub")
                        .map_err(map_algebra_err)?;
                }
                let constant = a.constant.sub_ref(&b.constant);
                limits
                    .check_coeff(&constant, "open_repair affine sub")
                    .map_err(map_algebra_err)?;
                vals.push(AffineLinear { coeffs, constant });
            }
            Frame::Mul => {
                let b = vals.pop().expect("open_repair mul rhs");
                let a = vals.pop().expect("open_repair mul lhs");
                let a_is_const = a.coeffs.iter().all(|c| c.coeff_is_zero());
                let b_is_const = b.coeffs.iter().all(|c| c.coeff_is_zero());
                if a_is_const {
                    crate::control::check_cancelled_silence("open_repair affine mul")?;
                    let coeffs: Vec<C> = b
                        .coeffs
                        .into_iter()
                        .map(|c| {
                            let prod = c.mul_ref(&a.constant);
                            limits
                                .check_coeff(&prod, "open_repair affine mul")
                                .map_err(map_algebra_err)?;
                            Ok(prod)
                        })
                        .collect::<Result<_, SilenceReason>>()?;
                    let constant = a.constant.mul_ref(&b.constant);
                    limits
                        .check_coeff(&constant, "open_repair affine mul")
                        .map_err(map_algebra_err)?;
                    vals.push(AffineLinear { coeffs, constant });
                } else if b_is_const {
                    crate::control::check_cancelled_silence("open_repair affine mul")?;
                    let coeffs: Vec<C> = a
                        .coeffs
                        .into_iter()
                        .map(|c| {
                            let prod = c.mul_ref(&b.constant);
                            limits
                                .check_coeff(&prod, "open_repair affine mul")
                                .map_err(map_algebra_err)?;
                            Ok(prod)
                        })
                        .collect::<Result<_, SilenceReason>>()?;
                    let constant = a.constant.mul_ref(&b.constant);
                    limits
                        .check_coeff(&constant, "open_repair affine mul")
                        .map_err(map_algebra_err)?;
                    vals.push(AffineLinear { coeffs, constant });
                } else {
                    return Ok(None);
                }
            }
            Frame::Pow(exp) => {
                let a = vals.pop().expect("open_repair pow");
                if a.coeffs.iter().all(|c| c.coeff_is_zero()) {
                    limits
                        .check_coeff(&a.constant, "open_repair affine pow")
                        .map_err(map_algebra_err)?;
                    let mut acc = zero.one_like();
                    let mut cur = a.constant;
                    let mut rem = exp;
                    while rem > 0 {
                        crate::control::check_cancelled_silence("open_repair affine pow")?;
                        if rem & 1 == 1 {
                            acc = acc.mul_ref(&cur);
                            limits
                                .check_coeff(&acc, "open_repair affine pow")
                                .map_err(map_algebra_err)?;
                        }
                        rem >>= 1;
                        if rem > 0 {
                            cur = cur.mul_ref(&cur);
                            limits
                                .check_coeff(&cur, "open_repair affine pow")
                                .map_err(map_algebra_err)?;
                        }
                    }
                    vals.push(AffineLinear {
                        coeffs: vec![z.clone(); n_vars],
                        constant: acc,
                    });
                } else {
                    return Ok(None);
                }
            }
        }
    }
    Ok(vals.pop())
}

fn laws_to_system<C: FieldCoeff>(
    laws: &[OpenRepairLawSpec],
    vars: &[String],
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<(Vec<Vec<C>>, Vec<C>), SilenceReason> {
    let var_index: BTreeMap<String, usize> = vars
        .iter()
        .enumerate()
        .map(|(i, v)| (v.clone(), i))
        .collect();
    let n = vars.len();
    let mut rows = Vec::with_capacity(laws.len());
    let mut rhs = Vec::with_capacity(laws.len());
    for l in laws {
        let Some(lin) = extract_affine_linear(&l.poly, &var_index, n, domain, zero, limits)? else {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "affine_family_laws".to_owned(),
                detail: format!("law `{}` is nonlinear", l.name),
            });
        };
        rows.push(lin.coeffs);
        rhs.push(lin.constant.neg_ref());
    }
    Ok((rows, rhs))
}

struct ProjectedScope<C: FieldCoeff> {
    empty: bool,
    shared_rref_rows: Vec<Vec<C>>,
    shared_dim: Option<usize>,
    particular: Option<Vec<C>>,
    kernel_basis: Vec<Vec<C>>,
    base_mat: Vec<Vec<C>>,
    base_rhs: Vec<C>,
}

struct SideScopeProjectInput<'a, C: FieldCoeff> {
    base_rows: &'a [Vec<C>],
    base_rhs: &'a [C],
    internal_vars: &'a [String],
    internal_candidates: &'a [String],
    shared_vars: &'a [String],
    shared_candidates: &'a [String],
    allowed_internal: &'a [String],
    allowed_shared: &'a [String],
    zero: &'a C,
    limits: &'a ShigureLimits,
}

fn project_side_scope<C: FieldCoeff>(
    input: SideScopeProjectInput<'_, C>,
) -> Result<ProjectedScope<C>, SilenceReason> {
    let SideScopeProjectInput {
        base_rows,
        base_rhs,
        internal_vars,
        internal_candidates,
        shared_vars,
        shared_candidates,
        allowed_internal,
        allowed_shared,
        zero,
        limits,
    } = input;
    let n_int = internal_vars.len();
    let n_sh = shared_vars.len();
    let total_vars = n_int + n_sh;
    let var_pos: BTreeMap<&str, usize> = internal_vars
        .iter()
        .chain(shared_vars.iter())
        .enumerate()
        .map(|(i, v)| (v.as_str(), i))
        .collect();
    let allowed_int_set: BTreeSet<&str> = allowed_internal.iter().map(String::as_str).collect();
    let allowed_sh_set: BTreeSet<&str> = allowed_shared.iter().map(String::as_str).collect();

    let mut mat = base_rows.to_vec();
    let mut rhs = base_rhs.to_vec();
    for c in internal_candidates {
        if !allowed_int_set.contains(c.as_str())
            && let Some(&col) = var_pos.get(c.as_str())
        {
            let mut row = vec![zero.zero_like(); total_vars];
            row[col] = zero.one_like();
            mat.push(row);
            rhs.push(zero.zero_like());
        }
    }
    for c in shared_candidates {
        if !allowed_sh_set.contains(c.as_str())
            && let Some(&col) = var_pos.get(c.as_str())
        {
            let mut row = vec![zero.zero_like(); total_vars];
            row[col] = zero.one_like();
            mat.push(row);
            rhs.push(zero.zero_like());
        }
    }

    let mut aug = Vec::with_capacity(mat.len());
    for (r, b) in mat.iter().zip(&rhs) {
        let mut row = r.clone();
        row.push(b.clone());
        aug.push(row);
    }
    let full_rref = nonzero_rref_rows(&aug, total_vars + 1, zero)?;
    let sol = solve_affine_field(&mat, &rhs, total_vars, zero).map_err(map_algebra_err)?;
    match sol {
        AffineSolutionField::Inconsistent { .. } => Ok(ProjectedScope {
            empty: true,
            shared_rref_rows: Vec::new(),
            shared_dim: None,
            particular: None,
            kernel_basis: Vec::new(),
            base_mat: mat,
            base_rhs: rhs,
        }),
        AffineSolutionField::Consistent {
            particular,
            kernel_basis,
            ..
        } => {
            let mut sh_aug = Vec::new();
            for row in &full_rref.matrix {
                if row[..n_int].iter().all(|c| c.coeff_is_zero()) {
                    sh_aug.push(row[n_int..].to_vec());
                }
            }
            let sh_rref = nonzero_rref_rows(&sh_aug, n_sh + 1, zero)?;
            limits
                .check_poly_terms(sh_rref.matrix.len(), "open_repair shared projection")
                .map_err(map_algebra_err)?;
            let sh_part = particular[n_int..].to_vec();
            let sh_ker: Vec<Vec<C>> = kernel_basis
                .into_iter()
                .map(|v| v[n_int..].to_vec())
                .collect();
            Ok(ProjectedScope {
                empty: false,
                shared_dim: Some(n_sh.saturating_sub(sh_rref.rank)),
                shared_rref_rows: sh_rref.matrix,
                particular: Some(sh_part),
                kernel_basis: sh_ker,
                base_mat: mat,
                base_rhs: rhs,
            })
        }
    }
}

fn satisfies_rref<C: FieldCoeff>(pt: &[C], rref_rows: &[Vec<C>], zero: &C) -> bool {
    let n = pt.len();
    for row in rref_rows {
        let mut acc = zero.zero_like();
        for (a, x) in row[..n].iter().zip(pt) {
            acc = acc.add_ref(&a.mul_ref(x));
        }
        if acc != row[n] {
            return false;
        }
    }
    true
}

fn find_diff_point<C: FieldCoeff>(
    source: &ProjectedScope<C>,
    target: &ProjectedScope<C>,
    zero: &C,
) -> Option<Vec<C>> {
    let p = source.particular.as_ref()?;
    if target.empty || !satisfies_rref(p, &target.shared_rref_rows, zero) {
        return Some(p.clone());
    }
    for v in &source.kernel_basis {
        let cand: Vec<C> = p.iter().zip(v).map(|(a, b)| a.add_ref(b)).collect();
        if !satisfies_rref(&cand, &target.shared_rref_rows, zero) {
            return Some(cand);
        }
    }
    None
}

fn side_realizable_at<C: FieldCoeff>(
    mat: &[Vec<C>],
    rhs: &[C],
    n_int: usize,
    shared_pt: &[C],
    zero: &C,
) -> Result<bool, SilenceReason> {
    let mut sub_mat = Vec::with_capacity(mat.len());
    let mut sub_rhs = Vec::with_capacity(rhs.len());
    for (row, b) in mat.iter().zip(rhs) {
        let mut fixed_val = zero.zero_like();
        for (a, val) in row[n_int..].iter().zip(shared_pt) {
            fixed_val = fixed_val.add_ref(&a.mul_ref(val));
        }
        sub_mat.push(row[..n_int].to_vec());
        sub_rhs.push(b.sub_ref(&fixed_val));
    }
    match solve_affine_field(&sub_mat, &sub_rhs, n_int, zero).map_err(map_algebra_err)? {
        AffineSolutionField::Consistent { verified, .. } => Ok(verified),
        AffineSolutionField::Inconsistent { .. } => Ok(false),
    }
}

pub(super) fn canonical_rref_aug<C: FieldCoeff>(
    mat: &[Vec<C>],
    rhs: &[C],
    n_vars: usize,
    zero: &C,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    let aug: Vec<Vec<C>> = mat
        .iter()
        .zip(rhs)
        .map(|(r, b)| {
            let mut row = r.clone();
            row.push(b.clone());
            row
        })
        .collect();
    Ok(nonzero_rref_rows(&aug, n_vars + 1, zero)?.matrix)
}

pub(super) fn solve_internal_replace<C: FieldCoeff>(
    ir: &InternalReplaceSpec,
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
    clauses: &mut Vec<MathClause>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<ReplaceOutcome, SilenceReason> {
    let total_cells = ir.shared_vars.len()
        + ir.external_vars.len()
        + ir.before_side.internal_vars.len()
        + ir.before_side.laws.len()
        + ir.after_side.internal_vars.len()
        + ir.after_side.laws.len();
    if total_cells > limits.max_open_repair_cells {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_open_repair_cells".to_owned(),
            limit: limits.max_open_repair_cells as u64,
            observed: total_cells as u64,
            detail: format!(
                "internal_replace var+law count {total_cells} exceeds limit ({})",
                limits.max_open_repair_cells
            ),
        });
    }
    if ir.scopes.len() > limits.max_open_repair_scopes {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_open_repair_scopes".to_owned(),
            limit: limits.max_open_repair_scopes as u64,
            observed: ir.scopes.len() as u64,
            detail: format!(
                "internal_replace scope count {} exceeds limit ({})",
                ir.scopes.len(),
                limits.max_open_repair_scopes
            ),
        });
    }

    if ir.nonlinear_out_of_scope {
        let msg = "nonlinear_out_of_scope flagged in internal_replace".to_owned();
        checks.push(ApplicabilityCheck::failed(
            "affine_family_laws",
            MathClause::AatCh11Prop11Dot10,
            &msg,
        ));
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "affine_family_laws".to_owned(),
            detail: msg,
        });
    }

    // Closed-cover law dependency check: reject laws referencing external_vars (e.g., x = y leak)
    let ext_set: BTreeSet<&str> = ir.external_vars.iter().map(String::as_str).collect();
    let mut leaked_vars = BTreeSet::new();
    let mut violating_laws = Vec::new();
    for (side, laws) in [
        ("before", &ir.before_side.laws),
        ("after", &ir.after_side.laws),
    ] {
        for l in laws {
            let mut vars = BTreeSet::new();
            collect_vars_in_expr(&l.poly, &mut vars);
            let mut law_leaked = false;
            for v in vars {
                if ext_set.contains(v.as_str()) {
                    leaked_vars.insert(v);
                    law_leaked = true;
                }
            }
            if law_leaked {
                violating_laws.push(format!("{side}.{}", l.name));
            }
        }
    }
    if !violating_laws.is_empty() {
        let leaked: Vec<String> = leaked_vars.into_iter().collect();
        let detail = format!(
            "law(s) [{}] depend on external variable(s) [{}] omitted from shared boundary W",
            violating_laws.join(", "),
            leaked.join(", ")
        );
        checks.push(ApplicabilityCheck::failed(
            "closed_cover_law_dependency",
            MathClause::AatCh11Cor11Dot25,
            &detail,
        ));
        return Ok(ReplaceOutcome {
            detail: InternalReplaceDetail {
                closed_cover_valid: false,
                boundary_counterexample: Some(BoundaryCounterexample {
                    leaked_external_vars: leaked,
                    violating_laws,
                    detail: detail.clone(),
                }),
                all_shared_relations_equal: false,
                scope_results: Vec::new(),
                subdivision_verified: None,
                strict_iso_verified: None,
                groupoid_equivalent: None,
                witness_detail: None,
                reevaluation: ReevalCheck {
                    checked: true,
                    matched: false,
                    detail: detail.clone(),
                },
            },
            closed_cover_failure: Some(SilenceReason::ApplicabilityConditionNotMet {
                condition: "closed_cover_law_dependency".to_owned(),
                detail,
            }),
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "closed_cover_law_dependency",
        MathClause::AatCh11Cor11Dot25,
    ));

    let b_vars: Vec<String> = ir
        .before_side
        .internal_vars
        .iter()
        .chain(ir.shared_vars.iter())
        .cloned()
        .collect();
    let a_vars: Vec<String> = ir
        .after_side
        .internal_vars
        .iter()
        .chain(ir.shared_vars.iter())
        .cloned()
        .collect();
    let before_sys = match laws_to_system(&ir.before_side.laws, &b_vars, domain, zero, limits) {
        Ok(sys) => sys,
        Err(reason) => {
            if let SilenceReason::ApplicabilityConditionNotMet { condition, detail } = &reason {
                checks.push(ApplicabilityCheck::failed(
                    condition.clone(),
                    MathClause::AatCh11Prop11Dot10,
                    detail.clone(),
                ));
            }
            return Err(reason);
        }
    };
    let after_sys = match laws_to_system(&ir.after_side.laws, &a_vars, domain, zero, limits) {
        Ok(sys) => sys,
        Err(reason) => {
            if let SilenceReason::ApplicabilityConditionNotMet { condition, detail } = &reason {
                checks.push(ApplicabilityCheck::failed(
                    condition.clone(),
                    MathClause::AatCh11Prop11Dot10,
                    detail.clone(),
                ));
            }
            return Err(reason);
        }
    };
    checks.push(ApplicabilityCheck::passed(
        "affine_family_laws",
        MathClause::AatCh11Prop11Dot10,
    ));

    let default_scope;
    let scopes: &[OpenRepairScopeSpec] = if ir.scopes.is_empty() {
        default_scope = [OpenRepairScopeSpec {
            name: "all".to_owned(),
            shared_allowed: ir.shared_candidates.clone(),
            before_allowed: ir.before_side.internal_candidates.clone(),
            after_allowed: ir.after_side.internal_candidates.clone(),
        }];
        &default_scope
    } else {
        &ir.scopes
    };

    let mut scope_results = Vec::with_capacity(scopes.len());
    let mut scope_systems = Vec::with_capacity(scopes.len());
    let mut all_equal = true;
    let mut reeval_ok = true;

    for sc in scopes {
        check_cancelled("open_repair_scope").map_err(map_algebra_err)?;
        let bp = project_side_scope(SideScopeProjectInput {
            base_rows: &before_sys.0,
            base_rhs: &before_sys.1,
            internal_vars: &ir.before_side.internal_vars,
            internal_candidates: &ir.before_side.internal_candidates,
            shared_vars: &ir.shared_vars,
            shared_candidates: &ir.shared_candidates,
            allowed_internal: &sc.before_allowed,
            allowed_shared: &sc.shared_allowed,
            zero,
            limits,
        })?;
        let ap = project_side_scope(SideScopeProjectInput {
            base_rows: &after_sys.0,
            base_rhs: &after_sys.1,
            internal_vars: &ir.after_side.internal_vars,
            internal_candidates: &ir.after_side.internal_candidates,
            shared_vars: &ir.shared_vars,
            shared_candidates: &ir.shared_candidates,
            allowed_internal: &sc.after_allowed,
            allowed_shared: &sc.shared_allowed,
            zero,
            limits,
        })?;
        let equal =
            bp.empty == ap.empty && (bp.empty || bp.shared_rref_rows == ap.shared_rref_rows);
        let pinning_counterexample = if equal {
            None
        } else if let Some(pt) = find_diff_point(&bp, &ap, zero) {
            let b_ok = side_realizable_at(
                &bp.base_mat,
                &bp.base_rhs,
                ir.before_side.internal_vars.len(),
                &pt,
                zero,
            )?;
            let a_ok = side_realizable_at(
                &ap.base_mat,
                &ap.base_rhs,
                ir.after_side.internal_vars.len(),
                &pt,
                zero,
            )?;
            if !b_ok || a_ok {
                reeval_ok = false;
            }
            let pt_map = ir
                .shared_vars
                .iter()
                .zip(&pt)
                .map(|(v, val)| (v.clone(), val.to_string()))
                .collect();
            Some(PinningCounterexample {
                side_realizable: "before_only".to_owned(),
                point: pt_map,
            })
        } else if let Some(pt) = find_diff_point(&ap, &bp, zero) {
            let b_ok = side_realizable_at(
                &bp.base_mat,
                &bp.base_rhs,
                ir.before_side.internal_vars.len(),
                &pt,
                zero,
            )?;
            let a_ok = side_realizable_at(
                &ap.base_mat,
                &ap.base_rhs,
                ir.after_side.internal_vars.len(),
                &pt,
                zero,
            )?;
            if b_ok || !a_ok {
                reeval_ok = false;
            }
            let pt_map = ir
                .shared_vars
                .iter()
                .zip(&pt)
                .map(|(v, val)| (v.clone(), val.to_string()))
                .collect();
            Some(PinningCounterexample {
                side_realizable: "after_only".to_owned(),
                point: pt_map,
            })
        } else {
            reeval_ok = false;
            None
        };

        if !equal {
            all_equal = false;
        }
        scope_systems.push((bp.base_mat, bp.base_rhs, ap.base_mat, ap.base_rhs));
        scope_results.push(ScopeSharedRelationEntry {
            scope: sc.name.clone(),
            shared_relation_equal: equal,
            before_empty: bp.empty,
            after_empty: ap.empty,
            before_shared_dim: bp.shared_dim,
            after_shared_dim: ap.shared_dim,
            pinning_counterexample,
        });
    }

    let mut witness_msgs = Vec::new();
    let subdivision_verified = if let Some(sub) = &ir.subdivision {
        push_clause_unique(clauses, MathClause::AatCh11Thm11Dot12);
        push_clause_unique(clauses, MathClause::AatCh11Thm11Dot9);
        let (ok, msg) =
            verify_subdivision_witness(ir, sub, &before_sys, &after_sys, domain, zero, limits)?;
        witness_msgs.push(msg);
        Some(ok && all_equal)
    } else {
        None
    };

    let strict_iso_verified = if let Some(iso) = &ir.strict_iso {
        push_clause_unique(clauses, MathClause::AatCh11Thm11Dot9);
        let (ok, msg) = verify_strict_iso_witness(ir, iso, &scope_systems, domain, zero, limits)?;
        witness_msgs.push(msg);
        Some(ok && all_equal)
    } else {
        None
    };

    let groupoid_equivalent = if subdivision_verified.is_none() && strict_iso_verified.is_none() {
        None
    } else {
        Some(
            all_equal
                && subdivision_verified.unwrap_or(true)
                && strict_iso_verified.unwrap_or(true),
        )
    };
    Ok(ReplaceOutcome {
        detail: InternalReplaceDetail {
            closed_cover_valid: true,
            boundary_counterexample: None,
            all_shared_relations_equal: all_equal,
            scope_results,
            subdivision_verified,
            strict_iso_verified,
            groupoid_equivalent,
            witness_detail: if witness_msgs.is_empty() {
                None
            } else {
                Some(witness_msgs.join("; "))
            },
            reevaluation: ReevalCheck {
                checked: true,
                matched: reeval_ok,
                detail: if reeval_ok {
                    "shared relation projections and pinning counterexamples verified".to_owned()
                } else {
                    "pinning counterexample reevaluation failed".to_owned()
                },
            },
        },
        closed_cover_failure: None,
    })
}
