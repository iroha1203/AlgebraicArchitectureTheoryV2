//! 複数解釈族・共有規則族の有限点列挙と 1 変数有理根定理。

use crate::algebra::{ExprBindings, FpElem, Poly, Rat, VarOrder};
use crate::ir::change::PointDomain;
use crate::ir::family::{CandidateSpace, CheckedFamilySpec, RealizationSpace};
use crate::ir::presentation::{CoordValue, Presentation};
use crate::ir::provenance::SourceRef;
use crate::ir::result::family_robustness::RealizationWitness;
use crate::ir::result::{EmptyWitness, SilenceReason};
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::solver::family_eval_scheme::{SchemeEnumInput, enumerate_scheme_realizations};
use crate::solver::preservation::map_algebra_silence;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// 係数域に応じた正確なスカラー値。
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ScalarVal {
    Q(Rat),
    Z(BigInt),
    Fp(FpElem),
}

impl ScalarVal {
    pub(crate) fn from_lit(lit: &ScalarLit, domain: &CoeffDomain) -> Result<Self, SilenceReason> {
        match (lit, domain) {
            (ScalarLit::Q { num, den }, CoeffDomain::Q) => Rat::new(num.clone(), den.clone())
                .map(ScalarVal::Q)
                .ok_or_else(|| SilenceReason::ApplicabilityConditionNotMet {
                    condition: "valid_rational_literal".to_owned(),
                    detail: "zero denominator in rational literal".to_owned(),
                }),
            (ScalarLit::Z(z), CoeffDomain::Q) => Ok(ScalarVal::Q(Rat::from_int(z.clone()))),
            (ScalarLit::Z(z), CoeffDomain::Z) => Ok(ScalarVal::Z(z.clone())),
            (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) if modulus == p => {
                if !crate::control::is_prime_checked(p, "family_eval_scalar")
                    .map_err(map_algebra_silence)?
                {
                    return Err(SilenceReason::ApplicabilityConditionNotMet {
                        condition: "prime_modulus".to_owned(),
                        detail: format!("modulus `{p}` is not prime"),
                    });
                }
                Ok(ScalarVal::Fp(FpElem::from_checked_prime(
                    BigInt::from(value.clone()),
                    p.clone(),
                )))
            }
            _ => Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "coeff_domain_match".to_owned(),
                detail: format!("literal {lit} does not match coefficient domain {domain}"),
            }),
        }
    }

    pub(crate) fn to_lit(&self) -> ScalarLit {
        match self {
            ScalarVal::Q(r) => r.to_scalar_lit(),
            ScalarVal::Z(z) => ScalarLit::Z(z.clone()),
            ScalarVal::Fp(f) => ScalarLit::Fp {
                value: f.value().clone(),
                modulus: f.modulus().clone(),
            },
        }
    }

    pub(crate) fn to_expr(&self) -> PolyExpr {
        PolyExpr::Const(self.to_lit())
    }

    pub(crate) fn to_display(&self) -> String {
        match self {
            ScalarVal::Q(r) => r.to_string(),
            ScalarVal::Z(z) => z.to_string(),
            ScalarVal::Fp(f) => f.to_string(),
        }
    }

    pub(crate) fn is_zero(&self) -> bool {
        match self {
            ScalarVal::Q(r) => r.is_zero(),
            ScalarVal::Z(z) => z.is_zero(),
            ScalarVal::Fp(f) => f.is_zero(),
        }
    }

    pub(crate) fn is_unit(&self) -> bool {
        match self {
            ScalarVal::Q(r) => !r.is_zero(),
            ScalarVal::Z(z) => z.abs().is_one(),
            ScalarVal::Fp(f) => !f.is_zero(),
        }
    }

    pub(crate) fn as_rat(&self) -> Result<Rat, SilenceReason> {
        match self {
            ScalarVal::Q(r) => Ok(r.clone()),
            ScalarVal::Z(z) => Ok(Rat::from_int(z.clone())),
            ScalarVal::Fp(_) => Err(SilenceReason::UnsupportedCoeffRing {
                domain: CoeffDomain::Q,
                detail: "cannot lift Fp element to Q".to_owned(),
            }),
        }
    }
}

pub(crate) fn scalar_from_rat_in_domain(r: Rat, domain: &CoeffDomain) -> ScalarVal {
    match domain {
        CoeffDomain::Z if r.den().is_one() => ScalarVal::Z(r.num().clone()),
        _ => ScalarVal::Q(r),
    }
}

pub(crate) fn scalar_eq(a: &ScalarVal, b: &ScalarVal) -> bool {
    match (a, b) {
        (ScalarVal::Fp(fa), ScalarVal::Fp(fb)) => fa == fb,
        (ScalarVal::Fp(_), _) | (_, ScalarVal::Fp(_)) => false,
        _ => a.as_rat().ok() == b.as_rat().ok(),
    }
}

/// 有限点または有限メンバーとして具象化された実現 $u \in U_b$。
#[derive(Clone, Debug)]
pub(crate) struct EnumRealization {
    pub member_id: Option<String>,
    pub values: Vec<ScalarVal>,
    pub assignments: BTreeMap<String, String>,
    pub is_raw_candidate: bool,
    pub origin: SourceRef,
    pub presentation: Option<Presentation>,
}

impl EnumRealization {
    pub(crate) fn to_witness(&self) -> RealizationWitness {
        RealizationWitness {
            member_id: self.member_id.clone(),
            assignments: self.assignments.clone(),
            is_raw_candidate: self.is_raw_candidate,
            origin: self.origin.clone(),
        }
    }
}

/// 有限点または有限メンバーとして具象化された共有候補 $c \in C_b$。
#[derive(Clone, Debug)]
pub(crate) struct EnumCandidate {
    pub candidate_id: Option<String>,
    pub values: Vec<ScalarVal>,
    pub assignments: BTreeMap<String, String>,
    pub origin: SourceRef,
}

#[derive(Clone, Debug)]
pub(crate) enum RealizationFiberEnum {
    Finite(Vec<EnumRealization>),
    NonFiniteScheme {
        sample_witness: Option<RealizationWitness>,
    },
}

#[derive(Clone, Debug)]
pub(crate) enum CandidateFiberEnum {
    Finite(Vec<EnumCandidate>),
    NonFiniteScheme,
}

pub(crate) fn build_assignment_map(
    names: &[String],
    vals: &[ScalarVal],
) -> BTreeMap<String, String> {
    names
        .iter()
        .zip(vals)
        .map(|(n, v)| (n.clone(), v.to_display()))
        .collect()
}

pub(crate) fn eval_expr_at(
    expr: &PolyExpr,
    vars: &VarOrder,
    vals: &[ScalarVal],
    domain: &CoeffDomain,
) -> Result<ScalarVal, SilenceReason> {
    let bind = ExprBindings::params_only(vars);
    match domain {
        CoeffDomain::Q => {
            let p = Poly::from_expr_q(expr, &bind).map_err(map_algebra_silence)?;
            let rs: Vec<Rat> = vals
                .iter()
                .map(ScalarVal::as_rat)
                .collect::<Result<_, _>>()?;
            Ok(ScalarVal::Q(p.eval_at(&rs).map_err(map_algebra_silence)?))
        }
        CoeffDomain::Z => {
            if vals.iter().all(|v| matches!(v, ScalarVal::Z(_)))
                && let Ok(p) = Poly::from_expr_z(expr, &bind)
            {
                let zs: Vec<BigInt> = vals
                    .iter()
                    .filter_map(|v| match v {
                        ScalarVal::Z(z) => Some(z.clone()),
                        _ => None,
                    })
                    .collect();
                return Ok(ScalarVal::Z(p.eval_at(&zs).map_err(map_algebra_silence)?));
            }
            let p = Poly::from_expr_q(expr, &bind).map_err(map_algebra_silence)?;
            let rs: Vec<Rat> = vals
                .iter()
                .map(ScalarVal::as_rat)
                .collect::<Result<_, _>>()?;
            let val = p.eval_at(&rs).map_err(map_algebra_silence)?;
            Ok(scalar_from_rat_in_domain(val, domain))
        }
        CoeffDomain::Fp(m) => {
            let p = Poly::from_expr_fp(expr, &bind, m).map_err(map_algebra_silence)?;
            let mut fs = Vec::with_capacity(vals.len());
            for v in vals {
                let ScalarVal::Fp(f) = v else {
                    return Err(SilenceReason::ApplicabilityConditionNotMet {
                        condition: "eval_expr_domain_match".to_owned(),
                        detail: "expected Fp scalar value in Fp evaluation".to_owned(),
                    });
                };
                fs.push(f.clone());
            }
            Ok(ScalarVal::Fp(p.eval_at(&fs).map_err(map_algebra_silence)?))
        }
    }
}

/// 1 変数多項式 $p(x) \in \mathbb{Q}[x]$ に対する汎用有理根定理。
/// 返り値第 2 要素 `exhausts_closure` は、返された有理根の重複度和が次数と一致し
/// 代数閉包上に他の根がないとき `true`。
pub(crate) fn univariate_rational_roots(
    poly: &Poly<Rat>,
) -> Result<(Vec<Rat>, bool), SilenceReason> {
    if poly.num_vars() != 1 {
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "univariate_polynomial_required".to_owned(),
            detail: format!("expected 1 variable, got {}", poly.num_vars()),
        });
    }
    if poly.is_zero() {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: "zero polynomial has infinitely many rational roots".to_owned(),
        });
    }
    let deg = poly.total_degree() as usize;
    if deg == 0 {
        return Ok((vec![], true));
    }
    let max_terms = crate::control::limit_get(|l| l.max_poly_terms);
    if deg.saturating_add(1) > max_terms {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_poly_terms".to_owned(),
            limit: max_terms as u64,
            observed: (deg as u64).saturating_add(1),
            detail: format!(
                "univariate rational root polynomial degree+1 ({}) exceeds max_poly_terms ({max_terms})",
                deg.saturating_add(1)
            ),
        });
    }

    let mut lcm_den = BigInt::one();
    for c in poly.terms().values() {
        lcm_den = lcm_den.lcm(c.den());
    }
    let mut coeffs = vec![BigInt::zero(); deg + 1];
    for (m, c) in poly.terms() {
        coeffs[m.exps()[0] as usize] = c.num() * (&lcm_den / c.den());
    }
    let max_coeff = crate::control::limit_get(|l| l.max_rational_root_coeff);
    let limit = BigInt::from(max_coeff);
    if coeffs.iter().any(|c| c.abs() > limit) {
        let max_abs = coeffs.iter().map(BigInt::abs).max().unwrap_or_default();
        let observed = max_abs
            .to_u64()
            .unwrap_or(u64::MAX)
            .max(max_coeff.saturating_add(1));
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_rational_root_coeff".to_owned(),
            limit: max_coeff,
            observed,
            detail: format!("univariate polynomial coefficient magnitude exceeds {max_coeff}"),
        });
    }

    let mut roots = Vec::new();
    let mut first_nz = 0usize;
    while first_nz <= deg && coeffs[first_nz].is_zero() {
        first_nz += 1;
    }
    if first_nz > 0 {
        roots.push(Rat::zero());
    }
    let trimmed = &coeffs[first_nz..];
    if trimmed.len() <= 1 {
        return Ok((roots, true));
    }

    let a0 = trimmed[0].abs().to_u64().unwrap_or(u64::MAX);
    let ad = trimmed[trimmed.len() - 1]
        .abs()
        .to_u64()
        .unwrap_or(u64::MAX);
    let num_divs = positive_divisors_u64(a0)?;
    let den_divs = positive_divisors_u64(ad)?;
    let mut candidates = BTreeSet::new();
    for p in &num_divs {
        for q in &den_divs {
            if p.gcd(q) != 1 {
                continue;
            }
            if let Some(pos) = Rat::new(BigInt::from(*p), BigInt::from(*q)) {
                candidates.insert(pos.clone());
                candidates.insert(-pos);
            }
        }
    }

    let mut poly_coeffs: Vec<Rat> = trimmed.iter().map(|z| Rat::from_int(z.clone())).collect();
    for cand in candidates {
        if eval_univariate_horner(&poly_coeffs, &cand).is_zero() {
            roots.push(cand.clone());
            while eval_univariate_horner(&poly_coeffs, &cand).is_zero() {
                poly_coeffs = synthetic_div_linear(&poly_coeffs, &cand);
            }
        }
    }
    let exhausted = poly_coeffs.len() == 1;
    roots.sort();
    roots.dedup();
    Ok((roots, exhausted))
}

fn positive_divisors_u64(n: u64) -> Result<Vec<u64>, SilenceReason> {
    if n == 0 {
        return Ok(vec![1]);
    }
    let mut divs = Vec::new();
    let mut d = 1u64;
    while d <= n / d {
        if n.is_multiple_of(d) {
            divs.push(d);
            let q = n / d;
            if d != q {
                divs.push(q);
            }
            let max_divs = crate::control::limit_get(|l| l.max_rational_root_divisors);
            if divs.len() > max_divs {
                return Err(SilenceReason::ResourceLimitExceeded {
                    limit_name: "max_rational_root_divisors".to_owned(),
                    limit: max_divs as u64,
                    observed: divs.len() as u64,
                    detail: format!("divisor count exceeded {max_divs}"),
                });
            }
        }
        d += 1;
    }
    divs.sort_unstable();
    Ok(divs)
}

fn eval_univariate_horner(coeffs: &[Rat], x: &Rat) -> Rat {
    let mut acc = Rat::zero();
    for c in coeffs.iter().rev() {
        acc = &(&acc * x) + c;
    }
    acc
}

fn synthetic_div_linear(coeffs: &[Rat], root: &Rat) -> Vec<Rat> {
    if coeffs.len() <= 1 {
        return coeffs.to_vec();
    }
    let deg = coeffs.len() - 1;
    let mut quot = vec![Rat::zero(); deg];
    let mut acc = coeffs[deg].clone();
    quot[deg - 1] = acc.clone();
    for i in (1..deg).rev() {
        acc = &(&acc * root) + &coeffs[i];
        quot[i - 1] = acc.clone();
    }
    quot
}

pub(crate) fn map_scalar_assignments(
    var_names: &[String],
    assignments: &BTreeMap<String, CoordValue>,
    domain: &CoeffDomain,
) -> Result<(Vec<ScalarVal>, BTreeMap<String, String>), SilenceReason> {
    let mut vals = Vec::with_capacity(var_names.len());
    let mut disp = BTreeMap::new();
    for v in var_names {
        let Some(cv) = assignments.get(v) else {
            return Err(SilenceReason::UnobservedDependency {
                slots: vec![v.clone()],
            });
        };
        let lit = match cv {
            CoordValue::Observed(lit) => lit,
            CoordValue::Missing => {
                return Err(SilenceReason::UnobservedDependency {
                    slots: vec![v.clone()],
                });
            }
            CoordValue::Symbolic => {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: "finite_member_observed".to_owned(),
                    detail: format!("coordinate `{v}` is symbolic in finite member"),
                });
            }
        };
        let sv = ScalarVal::from_lit(lit, domain)?;
        disp.insert(v.clone(), sv.to_display());
        vals.push(sv);
    }
    Ok((vals, disp))
}

pub(crate) fn enumerate_realizations_for_base(
    family: &CheckedFamilySpec,
    base_value: &[ScalarLit],
    point_domain: &PointDomain,
    max_points: usize,
) -> Result<(RealizationFiberEnum, Option<EmptyWitness>), SilenceReason> {
    enumerate_realizations_for_base_with_limit(
        family,
        base_value,
        point_domain,
        max_points,
        "max_enum_points",
    )
}

pub(crate) fn enumerate_realizations_for_base_with_limit(
    family: &CheckedFamilySpec,
    base_value: &[ScalarLit],
    point_domain: &PointDomain,
    max_points: usize,
    limit_name: &'static str,
) -> Result<(RealizationFiberEnum, Option<EmptyWitness>), SilenceReason> {
    let inner = family.inner();
    let domain = family.coeff_domain();
    let u_names = family.u_vars();
    let u_vars = VarOrder::new(u_names.to_vec()).map_err(map_algebra_silence)?;
    let target_b: Vec<ScalarVal> = base_value
        .iter()
        .map(|l| ScalarVal::from_lit(l, domain))
        .collect::<Result<Vec<_>, _>>()?;

    match &inner.realizations.space {
        RealizationSpace::FiniteMembers(members) => {
            if members.len() > max_points {
                return Err(SilenceReason::ResourceLimitExceeded {
                    limit_name: limit_name.to_owned(),
                    limit: max_points as u64,
                    observed: members.len() as u64,
                    detail: format!(
                        "realization member count {} exceeds enumeration limit ({max_points})",
                        members.len()
                    ),
                });
            }
            let mut out = Vec::new();
            for m in members {
                let (vals, disp) = map_scalar_assignments(u_names, &m.assignments, domain)?;
                let mut matches = true;
                for (q_expr, b_val) in inner.realizations.reading_q.iter().zip(&target_b) {
                    if !scalar_eq(&eval_expr_at(q_expr, &u_vars, &vals, domain)?, b_val) {
                        matches = false;
                        break;
                    }
                }
                if matches {
                    out.push(EnumRealization {
                        member_id: Some(m.id.clone()),
                        values: vals,
                        assignments: disp,
                        is_raw_candidate: m.is_raw_candidate,
                        origin: m.origin.clone(),
                        presentation: m.presentation.clone(),
                    });
                }
            }
            Ok((RealizationFiberEnum::Finite(out), None))
        }
        RealizationSpace::PolynomialScheme {
            equations,
            invertibles,
            is_raw_candidate,
            origin,
        } => enumerate_scheme_realizations(SchemeEnumInput {
            var_names: u_names,
            vars: &u_vars,
            equations,
            invertibles,
            reading_q: &inner.realizations.reading_q,
            base_value,
            domain,
            point_domain,
            is_raw_candidate: *is_raw_candidate,
            origin,
            max_points,
            limit_name,
        }),
    }
}

pub(crate) fn collect_family_origins(family: &CheckedFamilySpec) -> Vec<SourceRef> {
    let mut origins = Vec::new();
    let mut push_unique = |src: &SourceRef| {
        if !origins.contains(src) {
            origins.push(src.clone());
        }
    };
    for src in &family.inner().provenance.origins {
        push_unique(src);
    }
    match &family.inner().realizations.space {
        RealizationSpace::FiniteMembers(ms) => {
            for m in ms {
                push_unique(&m.origin);
            }
        }
        RealizationSpace::PolynomialScheme { origin, .. } => push_unique(origin),
    }
    match &family.inner().candidates.space {
        CandidateSpace::FiniteMembers(ms) => {
            for m in ms {
                push_unique(&m.origin);
            }
        }
        CandidateSpace::PolynomialScheme { origin, .. } => push_unique(origin),
    }
    origins
}

pub(crate) fn enumerate_candidates_for_base(
    family: &CheckedFamilySpec,
    base_value: &[ScalarLit],
    point_domain: &PointDomain,
    max_points: usize,
) -> Result<CandidateFiberEnum, SilenceReason> {
    enumerate_candidates_for_base_with_limit(
        family,
        base_value,
        point_domain,
        max_points,
        "max_enum_points",
    )
}

pub(crate) fn enumerate_candidates_for_base_with_limit(
    family: &CheckedFamilySpec,
    base_value: &[ScalarLit],
    point_domain: &PointDomain,
    max_points: usize,
    limit_name: &'static str,
) -> Result<CandidateFiberEnum, SilenceReason> {
    let inner = family.inner();
    let domain = family.coeff_domain();
    let c_names = family.c_vars();
    let c_vars = VarOrder::new(c_names.to_vec()).map_err(map_algebra_silence)?;
    let target_b: Vec<ScalarVal> = base_value
        .iter()
        .map(|l| ScalarVal::from_lit(l, domain))
        .collect::<Result<Vec<_>, _>>()?;

    match &inner.candidates.space {
        CandidateSpace::FiniteMembers(members) => {
            if members.len() > max_points {
                return Err(SilenceReason::ResourceLimitExceeded {
                    limit_name: limit_name.to_owned(),
                    limit: max_points as u64,
                    observed: members.len() as u64,
                    detail: format!(
                        "candidate member count {} exceeds enumeration limit ({max_points})",
                        members.len()
                    ),
                });
            }
            let mut out = Vec::new();
            for m in members {
                let (vals, disp) = map_scalar_assignments(c_names, &m.assignments, domain)?;
                let mut matches = true;
                for (pi_expr, b_val) in inner.candidates.pi.iter().zip(&target_b) {
                    if !scalar_eq(&eval_expr_at(pi_expr, &c_vars, &vals, domain)?, b_val) {
                        matches = false;
                        break;
                    }
                }
                if matches {
                    out.push(EnumCandidate {
                        candidate_id: Some(m.id.clone()),
                        values: vals,
                        assignments: disp,
                        origin: m.origin.clone(),
                    });
                }
            }
            Ok(CandidateFiberEnum::Finite(out))
        }
        CandidateSpace::PolynomialScheme {
            equations,
            invertibles,
            origin,
        } => {
            if let (RealizationFiberEnum::Finite(pts), _) =
                enumerate_scheme_realizations(SchemeEnumInput {
                    var_names: c_names,
                    vars: &c_vars,
                    equations,
                    invertibles,
                    reading_q: &inner.candidates.pi,
                    base_value,
                    domain,
                    point_domain,
                    is_raw_candidate: false,
                    origin,
                    max_points,
                    limit_name,
                })?
            {
                let out = pts
                    .into_iter()
                    .map(|p| EnumCandidate {
                        candidate_id: None,
                        values: p.values,
                        assignments: p.assignments,
                        origin: origin.clone(),
                    })
                    .collect();
                Ok(CandidateFiberEnum::Finite(out))
            } else {
                Ok(CandidateFiberEnum::NonFiniteScheme)
            }
        }
    }
}
