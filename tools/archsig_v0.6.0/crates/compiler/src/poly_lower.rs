//! 統一 IR 式・不変条件 → SHIGURE `PolyExpr` / `ScalarLit` / アフィン行変換器。

use archsig_common::control::Signal;
use archsig_eval::EvalError;
use archsig_ir::{
    BinaryOp, CoeffDomainStats, FieldState, IrRat, IrValue, IrView, OriginKind, OriginMode,
    ProvenanceRef, ResourceLimitInfo, TypedExpr, TypedExprKind, UnaryOp, UnifiedIr,
    collect_typed_coeff_stats,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::poly::{AlgebraError, Poly};
use archsig_shigure::algebra::poly_expr::{ExprBindings, VarOrder};
use archsig_shigure::algebra::scalar::{FpElem, Rat, RingCoeff};
use archsig_shigure::ir::provenance::{OriginKind as ShOriginKind, SourceRef};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet, HashSet};

const MAX_VIEW_INLINE_DEPTH: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolyLowerError {
    UnsupportedCoeffDomain(String),
    NonPolynomial(String),
    EqualityExpected(String),
    Nonlinear(String),
    Unobserved(BTreeSet<String>),
    Cancelled {
        signal: Signal,
        detail: String,
    },
    ResourceLimitExceeded {
        info: ResourceLimitInfo,
        detail: String,
    },
}

impl PolyLowerError {
    pub fn resource_limit(info: ResourceLimitInfo, detail: impl Into<String>) -> Self {
        Self::ResourceLimitExceeded {
            info,
            detail: detail.into(),
        }
    }

    pub fn message(&self) -> String {
        match self {
            PolyLowerError::UnsupportedCoeffDomain(s)
            | PolyLowerError::NonPolynomial(s)
            | PolyLowerError::EqualityExpected(s)
            | PolyLowerError::Nonlinear(s)
            | PolyLowerError::Cancelled { detail: s, .. }
            | PolyLowerError::ResourceLimitExceeded { detail: s, .. } => s.clone(),
            PolyLowerError::Unobserved(slots) => format!(
                "unobserved slot(s): {}",
                slots.iter().cloned().collect::<Vec<_>>().join(", ")
            ),
        }
    }
}

/// 変数環境と対象係数環を保持する多項式低下コンテキスト。
#[derive(Clone)]
pub struct PolyLowerEnv<'a> {
    pub ir: &'a UnifiedIr,
    pub snapshot_id: Option<&'a str>,
    #[allow(dead_code)]
    pub module_name: &'a str,
    pub domain: CoeffDomain,
    /// ローカル変数（ビュー仮引数・let 束縛・エンティティ名等）の式置換
    pub var_polys: BTreeMap<String, PolyExpr>,
    /// スナップショット個体またはエンティティ仮引数のマップ: var_name -> subject_id (実体) または prefix
    pub entity_params: BTreeSet<String>,
    /// エンティティフィールドの象徴変数名解決: `(entity_param, field_name) -> StateVar / ParamVar`
    pub field_vars: BTreeMap<(String, String), PolyExpr>,
    /// 後状態（`x.f'`）用の象徴式（未登録フィールドは `field_vars` すなわち不変 `x.f` へフォールバック）
    pub post_field_vars: BTreeMap<(String, String), PolyExpr>,
    /// パラメータ化スロット（引数名等）
    pub arg_vars: BTreeMap<String, PolyExpr>,
}

/// 実績の `ProvenanceRef` を SHIGURE の `SourceRef` へ写像する。
pub fn provenance_to_source_ref(p: &ProvenanceRef) -> SourceRef {
    let kind = match (p.origin_mode, p.origin_kind) {
        (_, OriginKind::StaticAnalysis) => ShOriginKind::StaticAnalysis,
        (_, OriginKind::RuntimeObservation) => ShOriginKind::RuntimeObservation,
        (OriginMode::Proposed, _) | (_, OriginKind::LlmCandidate) => ShOriginKind::LlmCandidate,
        (_, OriginKind::HumanAdopted) => ShOriginKind::HumanAdopted,
    };
    let mut sr = SourceRef::new(&p.origin_id, kind);
    if let Some(anc) = &p.anchor_path {
        let span = p.byte_span.map(|(a, b)| (a as u64, b as u64));
        sr = sr.with_location(anc, anc, span);
    }
    sr
}

/// `CoeffDomainStats` を検査し単一係数環（`Z` / `Q` / `Fp(p)`）へ解決する。
pub(crate) fn coeff_domain_from_stats(
    stats: &CoeffDomainStats,
    err_ctx: &str,
) -> Result<CoeffDomain, String> {
    if stats.fp_moduli.len() > 1
        || (!stats.fp_moduli.is_empty() && (stats.has_q || stats.effective_has_z()))
    {
        return Err(format!(
            "mixed finite-field and integer/rational types in {err_ctx}"
        ));
    }
    if stats.has_q && stats.effective_has_z() {
        return Err(format!("mixed Z and Q scalar types in {err_ctx}"));
    }
    if let Some(p) = stats.fp_moduli.iter().next() {
        Ok(CoeffDomain::Fp(p.clone()))
    } else if stats.has_q {
        Ok(CoeffDomain::Q)
    } else {
        Ok(CoeffDomain::Z)
    }
}

/// 式集合から単一の数値係数域（`Z` / `Q` / `Fp(p)`）を推論する。
///
/// エンティティ／矢印型については、全フィールドを無差別に走査するのではなく、
/// 式および展開された `view` 内で実際に参照されたフィールドのみを走査する。
pub fn detect_coeff_domain(
    exprs: &[&TypedExpr],
    params: &[(String, ResolvedType)],
    ir: &UnifiedIr,
    _module_name: &str,
) -> Result<CoeffDomain, PolyLowerError> {
    let mut stats = CoeffDomainStats::default();
    for (_, ty) in params {
        stats.record_ty(ty);
    }
    let mut visited_views = HashSet::new();
    for e in exprs {
        collect_typed_coeff_stats(
            e,
            &ir.visibility_cover.views,
            &mut stats,
            &mut visited_views,
        );
    }
    coeff_domain_from_stats(&stats, "polynomial task")
        .map_err(PolyLowerError::UnsupportedCoeffDomain)
}

pub(crate) fn entity_or_arrow_qname(ty: &ResolvedType) -> Option<&str> {
    match ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => Some(q.as_str()),
        _ => None,
    }
}

/// スキーマ型 `field_ty` と計算係数環 `domain` の双方を検証した上で `IrValue` を `ScalarLit` へ変換する。
/// `ResolvedType::Z` の値を `CoeffDomain::Q` へ暗黙昇格することは一切許さない。
pub fn scalar_from_typed_ir_value(
    value: &IrValue,
    field_ty: &ResolvedType,
    domain: &CoeffDomain,
) -> Option<ScalarLit> {
    match (value, field_ty, domain) {
        (IrValue::Int(n), ResolvedType::Z, CoeffDomain::Z) => Some(ScalarLit::int(n.clone())),
        (IrValue::Int(n), ResolvedType::Q, CoeffDomain::Q) => ScalarLit::rat(n.clone(), 1),
        (IrValue::Rat(r), ResolvedType::Q, CoeffDomain::Q) => {
            ScalarLit::rat(r.num().clone(), r.den().clone())
        }
        (IrValue::Fp { value: v, modulus }, ResolvedType::Fp(p), CoeffDomain::Fp(dp))
            if modulus == p && p == dp =>
        {
            ScalarLit::fp(v.clone(), modulus.clone())
        }
        (IrValue::Int(n), ResolvedType::Fp(p), CoeffDomain::Fp(dp)) if p == dp => {
            let m = BigInt::from(p.clone());
            ScalarLit::fp(n.mod_floor(&m), p.clone())
        }
        _ => None,
    }
}

/// `PolyExpr` 内で参照されている全状態変数名（`PolyExpr::StateVar(v)`）を収集する。
pub fn collect_poly_state_vars(poly: &PolyExpr, out: &mut BTreeSet<String>) {
    match poly {
        PolyExpr::StateVar(v) => {
            out.insert(v.clone());
        }
        PolyExpr::Neg(a) | PolyExpr::Pow(a, _) => collect_poly_state_vars(a, out),
        PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) | PolyExpr::Mul(a, b) => {
            collect_poly_state_vars(a, out);
            collect_poly_state_vars(b, out);
        }
        PolyExpr::Const(_)
        | PolyExpr::ArgVar(_)
        | PolyExpr::ParamVar(_)
        | PolyExpr::Unobserved { .. } => {}
    }
}

/// 論理式（等式の連言 `a == b and ...`）を `p_i = 0` 多項式残差列へ分解する。
pub fn formula_to_poly_equations(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
) -> Result<Vec<PolyExpr>, PolyLowerError> {
    formula_to_poly_equations_depth(expr, env, 0)
}

fn formula_to_poly_equations_depth(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
    depth: usize,
) -> Result<Vec<PolyExpr>, PolyLowerError> {
    if depth >= MAX_VIEW_INLINE_DEPTH {
        return Err(PolyLowerError::NonPolynomial(
            "view expansion depth exceeded".to_owned(),
        ));
    }
    match &expr.kind {
        TypedExprKind::Bool(true) => Ok(Vec::new()),
        TypedExprKind::Bool(false) => Ok(vec![PolyExpr::constant(int_to_scalar(
            &BigInt::from(1),
            &env.domain,
        )?)]),
        TypedExprKind::Binary {
            op: BinaryOp::And,
            lhs,
            rhs,
        } => {
            let mut out = formula_to_poly_equations_depth(lhs, env, depth)?;
            out.extend(formula_to_poly_equations_depth(rhs, env, depth)?);
            Ok(out)
        }
        TypedExprKind::Binary {
            op: BinaryOp::Eq,
            lhs,
            rhs,
        } => {
            let lp = expr_to_poly(lhs, env, depth)?;
            let rp = expr_to_poly(rhs, env, depth)?;
            Ok(vec![PolyExpr::diff(lp, rp)])
        }
        TypedExprKind::Let { name, value, body } => {
            let vp = expr_to_poly(value, env, depth)?;
            let mut next = env.clone();
            next.var_polys.insert(name.clone(), vp);
            formula_to_poly_equations_depth(body, &next, depth)
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            let Some(v) = env.ir.visibility_cover.views.get(view_qname) else {
                return Err(PolyLowerError::NonPolynomial(format!(
                    "unknown view `{view_qname}` in polynomial lowering"
                )));
            };
            let sub = build_view_sub_env(v, args, env, depth)?;
            formula_to_poly_equations_depth(&v.body, &sub, depth + 1)
        }
        _ => Err(PolyLowerError::EqualityExpected(
            "expected polynomial equality (`==` / `and`)".to_owned(),
        )),
    }
}

/// `ScalarLit` を係数域に従って生成する。
pub fn int_to_scalar(n: &BigInt, domain: &CoeffDomain) -> Result<ScalarLit, PolyLowerError> {
    match domain {
        CoeffDomain::Z => Ok(ScalarLit::int(n.clone())),
        CoeffDomain::Q => ScalarLit::rat(n.clone(), 1)
            .ok_or_else(|| PolyLowerError::UnsupportedCoeffDomain("invalid Q constant".into())),
        CoeffDomain::Fp(p) => ScalarLit::fp(n.clone(), p.clone()).ok_or_else(|| {
            PolyLowerError::UnsupportedCoeffDomain(format!("invalid Fp({p}) modulus"))
        }),
    }
}

pub fn expr_to_poly(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
    depth: usize,
) -> Result<PolyExpr, PolyLowerError> {
    if depth >= MAX_VIEW_INLINE_DEPTH {
        return Err(PolyLowerError::NonPolynomial(
            "view expansion depth exceeded".to_owned(),
        ));
    }
    match &expr.kind {
        TypedExprKind::Int(n) => Ok(PolyExpr::constant(int_to_scalar(n, &env.domain)?)),
        TypedExprKind::Rat { num, den } => {
            if !matches!(env.domain, CoeffDomain::Q) {
                return Err(PolyLowerError::UnsupportedCoeffDomain(format!(
                    "rational literal requires Q domain, found {}",
                    env.domain
                )));
            }
            ScalarLit::rat(num.clone(), den.clone())
                .map(PolyExpr::constant)
                .ok_or_else(|| PolyLowerError::UnsupportedCoeffDomain("zero denominator".into()))
        }
        TypedExprKind::Fp { value, modulus } => {
            if env.domain != CoeffDomain::Fp(modulus.clone()) {
                return Err(PolyLowerError::UnsupportedCoeffDomain(format!(
                    "Fp({}) literal mismatches {}",
                    modulus, env.domain
                )));
            }
            ScalarLit::fp(value.clone(), modulus.clone())
                .map(PolyExpr::constant)
                .ok_or_else(|| PolyLowerError::UnsupportedCoeffDomain("invalid Fp literal".into()))
        }
        TypedExprKind::Var(name) => {
            if let Some(p) = env.var_polys.get(name) {
                return Ok(p.clone());
            }
            if let Some(p) = env.arg_vars.get(name) {
                return Ok(p.clone());
            }
            Err(PolyLowerError::NonPolynomial(format!(
                "unknown variable `{name}` in polynomial lowering"
            )))
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            let Some(v) = env.ir.visibility_cover.views.get(view_qname) else {
                return Err(PolyLowerError::NonPolynomial(format!(
                    "unknown view `{view_qname}` in polynomial lowering"
                )));
            };
            inline_view_typed_call(v, args, env, depth)
        }
        TypedExprKind::FieldAccess {
            target,
            field,
            primed,
            ..
        } => {
            if let TypedExprKind::Var(param) = &target.kind {
                if *primed
                    && let Some(pv) = env.post_field_vars.get(&(param.clone(), field.clone()))
                {
                    return Ok(pv.clone());
                }
                if let Some(pv) = env.field_vars.get(&(param.clone(), field.clone())) {
                    return Ok(pv.clone());
                }
                if !env.entity_params.contains(param)
                    && let Some(sid) = env.snapshot_id
                    && let Some(snap) = env.ir.object_model.snapshots.get(sid)
                    && let Some(subj) = snap.subjects.get(param)
                {
                    return subject_field_to_poly(subj, field, &env.domain);
                }
            }
            Err(PolyLowerError::NonPolynomial(format!(
                "unsupported field access `.{field}` in polynomial lowering"
            )))
        }
        TypedExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Ok(PolyExpr::negate(expr_to_poly(inner, env, depth)?)),
        TypedExprKind::Pow { base, exp } => {
            Ok(PolyExpr::pow(expr_to_poly(base, env, depth)?, *exp))
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            let lp = expr_to_poly(lhs, env, depth)?;
            let rp = expr_to_poly(rhs, env, depth)?;
            match op {
                BinaryOp::Add => Ok(PolyExpr::sum(lp, rp)),
                BinaryOp::Sub => Ok(PolyExpr::diff(lp, rp)),
                BinaryOp::Mul => Ok(PolyExpr::prod(lp, rp)),
                _ => Err(PolyLowerError::NonPolynomial(format!(
                    "operator `{op:?}` is not a polynomial ring operator"
                ))),
            }
        }
        TypedExprKind::Let { name, value, body } => {
            let vp = expr_to_poly(value, env, depth)?;
            let mut next = env.clone();
            next.var_polys.insert(name.clone(), vp);
            expr_to_poly(body, &next, depth)
        }
        _ => Err(PolyLowerError::NonPolynomial(
            "non-polynomial expression construct".to_owned(),
        )),
    }
}

fn subject_field_to_poly(
    subj: &archsig_ir::IrSubject,
    field: &str,
    domain: &CoeffDomain,
) -> Result<PolyExpr, PolyLowerError> {
    match subj.fields.get(field) {
        Some(FieldState::Known { value, ty, .. }) => scalar_from_typed_ir_value(value, ty, domain)
            .map(PolyExpr::constant)
            .ok_or_else(|| {
                PolyLowerError::UnsupportedCoeffDomain(format!(
                    "field `{}.{field}` type `{ty:?}` does not match {domain}",
                    subj.id
                ))
            }),
        Some(FieldState::Missing { .. }) => Ok(PolyExpr::unobserved(
            format!("{}.{field}", subj.id),
            Some(provenance_to_source_ref(&subj.provenance)),
        )),
        None => Err(PolyLowerError::NonPolynomial(format!(
            "missing schema field `{}.{field}`",
            subj.id
        ))),
    }
}

pub(crate) fn build_view_sub_env<'a>(
    v: &'a IrView,
    args: &[TypedExpr],
    env: &PolyLowerEnv<'a>,
    depth: usize,
) -> Result<PolyLowerEnv<'a>, PolyLowerError> {
    if v.params.len() != args.len() {
        return Err(PolyLowerError::NonPolynomial(format!(
            "view `{}` arity mismatch",
            v.qname
        )));
    }
    let mut sub = PolyLowerEnv {
        ir: env.ir,
        snapshot_id: env.snapshot_id,
        module_name: &v.module,
        domain: env.domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: BTreeSet::new(),
        field_vars: BTreeMap::new(),
        post_field_vars: BTreeMap::new(),
        arg_vars: BTreeMap::new(),
    };
    for ((pname, pty), arg_expr) in v.params.iter().zip(args.iter()) {
        if entity_or_arrow_qname(pty).is_some() {
            let TypedExprKind::Var(caller_name) = &arg_expr.kind else {
                return Err(PolyLowerError::NonPolynomial(format!(
                    "view `{}` entity/arrow parameter `{pname}` requires variable argument",
                    v.qname
                )));
            };
            let mut copied_any = false;
            for ((ep, f), poly) in &env.field_vars {
                if ep == caller_name {
                    sub.field_vars
                        .insert((pname.clone(), f.clone()), poly.clone());
                    copied_any = true;
                }
            }
            for ((ep, f), poly) in &env.post_field_vars {
                if ep == caller_name {
                    sub.post_field_vars
                        .insert((pname.clone(), f.clone()), poly.clone());
                    copied_any = true;
                }
            }
            sub.entity_params.insert(pname.clone());
            if !copied_any && !env.entity_params.contains(caller_name) {
                let Some(subj) = env
                    .snapshot_id
                    .and_then(|sid| env.ir.object_model.snapshots.get(sid))
                    .and_then(|snap| snap.subjects.get(caller_name))
                else {
                    return Err(PolyLowerError::NonPolynomial(format!(
                        "unknown entity argument `{caller_name}` for view `{}`",
                        v.qname
                    )));
                };
                for fname in subj.fields.keys() {
                    if let Ok(poly) = subject_field_to_poly(subj, fname, &env.domain) {
                        sub.field_vars.insert((pname.clone(), fname.clone()), poly);
                    }
                }
            }
        } else {
            let ap = expr_to_poly(arg_expr, env, depth + 1)?;
            sub.var_polys.insert(pname.clone(), ap);
        }
    }
    Ok(sub)
}

fn inline_view_typed_call(
    v: &IrView,
    args: &[TypedExpr],
    env: &PolyLowerEnv<'_>,
    depth: usize,
) -> Result<PolyExpr, PolyLowerError> {
    let sub = build_view_sub_env(v, args, env, depth)?;
    expr_to_poly(&v.body, &sub, depth + 1)
}

fn map_alg_err_to_poly_lower(err: AlgebraError) -> PolyLowerError {
    match err {
        AlgebraError::Cancelled { signal, detail } => PolyLowerError::Cancelled { signal, detail },
        AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        } => PolyLowerError::resource_limit(
            ResourceLimitInfo::new(limit_name, limit, observed),
            detail,
        ),
        AlgebraError::UnobservedDependency { slots } => {
            PolyLowerError::Unobserved(slots.into_iter().collect())
        }
        AlgebraError::DomainMismatch { expected, actual } => {
            PolyLowerError::UnsupportedCoeffDomain(format!(
                "coefficient domain mismatch: expected {expected}, got {actual}"
            ))
        }
        AlgebraError::InvalidPrimeModulus { modulus } => {
            PolyLowerError::UnsupportedCoeffDomain(format!("invalid prime modulus Fp({modulus})"))
        }
        AlgebraError::UnknownVariable { name } => {
            PolyLowerError::NonPolynomial(format!("unknown variable `{name}`"))
        }
        AlgebraError::ArityMismatch { expected, actual } => PolyLowerError::NonPolynomial(format!(
            "arity mismatch: expected {expected}, got {actual}"
        )),
        AlgebraError::OutOfScope { detail } => PolyLowerError::NonPolynomial(detail),
    }
}

fn affine_poly_lits<C: RingCoeff>(
    poly: Poly<C>,
    n: usize,
    to_lit: impl Fn(C) -> Option<ScalarLit>,
) -> Option<(Vec<ScalarLit>, ScalarLit)> {
    let (row, c) = poly.try_affine_row(n)?;
    Some((
        row.into_iter().map(&to_lit).collect::<Option<Vec<_>>>()?,
        to_lit(c)?,
    ))
}

/// `ExprBindings` を用いて `PolyExpr` を `Poly` 経由でアフィン形式へ変換する。
pub(crate) fn polyexpr_to_affine_row(
    pe: &PolyExpr,
    bindings: &ExprBindings,
    var_order: &VarOrder,
    domain: &CoeffDomain,
) -> Result<Option<(Vec<ScalarLit>, ScalarLit)>, PolyLowerError> {
    let n = var_order.len();
    Ok(match domain {
        CoeffDomain::Q => {
            let p = Poly::from_expr_q(pe, bindings).map_err(map_alg_err_to_poly_lower)?;
            affine_poly_lits(p, n, |r| ScalarLit::rat(r.num().clone(), r.den().clone()))
        }
        CoeffDomain::Z => {
            let p = Poly::from_expr_z(pe, bindings).map_err(map_alg_err_to_poly_lower)?;
            affine_poly_lits(p, n, |z| Some(ScalarLit::Z(z)))
        }
        CoeffDomain::Fp(m) => {
            let p = Poly::from_expr_fp(pe, bindings, m).map_err(map_alg_err_to_poly_lower)?;
            affine_poly_lits(p, n, |fp| {
                ScalarLit::fp(BigInt::from(fp.value().clone()), m.clone())
            })
        }
    })
}

/// アフィン形式 `a_0*x_0 + ... + a_{n-1}*x_{n-1} = rhs`（`poly = 0`）を抽出する。
pub fn poly_to_affine_row(
    poly: &PolyExpr,
    var_names: &[String],
    domain: &CoeffDomain,
) -> Result<(Vec<ScalarLit>, ScalarLit), PolyLowerError> {
    let mut unobserved = BTreeSet::new();
    poly.collect_unobserved(&mut unobserved);
    if !unobserved.is_empty() {
        return Err(PolyLowerError::Unobserved(unobserved));
    }
    match domain {
        CoeffDomain::Z => eval_affine_to_lits(
            poly,
            var_names,
            &BigInt::zero(),
            |s| match s {
                ScalarLit::Z(n) => Ok(n.clone()),
                _ => Err(PolyLowerError::UnsupportedCoeffDomain(format!(
                    "scalar `{s}` does not match {domain}"
                ))),
            },
            |c| Ok(ScalarLit::int(c.clone())),
        ),
        CoeffDomain::Q => eval_affine_to_lits(
            poly,
            var_names,
            &Rat::zero(),
            |s| match s {
                ScalarLit::Q { num, den } => Rat::new(num.clone(), den.clone()).ok_or_else(|| {
                    PolyLowerError::UnsupportedCoeffDomain("zero denominator".into())
                }),
                _ => Err(PolyLowerError::UnsupportedCoeffDomain(format!(
                    "scalar `{s}` does not match {domain}"
                ))),
            },
            |c| {
                ScalarLit::rat(c.num().clone(), c.den().clone())
                    .ok_or_else(|| PolyLowerError::UnsupportedCoeffDomain("zero den".into()))
            },
        ),
        CoeffDomain::Fp(m) => {
            let zero_fp = FpElem::try_zero(m.clone()).map_err(|e| match e {
                AlgebraError::Cancelled { signal, detail } => {
                    PolyLowerError::Cancelled { signal, detail }
                }
                AlgebraError::ResourceLimitExceeded {
                    limit_name,
                    limit,
                    observed,
                    detail,
                } => PolyLowerError::resource_limit(
                    ResourceLimitInfo::new(limit_name, limit, observed),
                    detail,
                ),
                _ => PolyLowerError::UnsupportedCoeffDomain(format!("invalid Fp({m}) modulus")),
            })?;
            eval_affine_to_lits(
                poly,
                var_names,
                &zero_fp,
                |s| match s {
                    ScalarLit::Fp { value, modulus } if modulus == m => {
                        Ok(zero_fp.with_same_modulus(BigInt::from(value.clone())))
                    }
                    _ => Err(PolyLowerError::UnsupportedCoeffDomain(format!(
                        "scalar `{s}` does not match {domain}"
                    ))),
                },
                |c: &FpElem| {
                    ScalarLit::fp(BigInt::from(c.value().clone()), m.clone())
                        .ok_or_else(|| PolyLowerError::UnsupportedCoeffDomain("bad Fp".into()))
                },
            )
        }
    }
}

fn eval_affine_to_lits<C: RingCoeff>(
    poly: &PolyExpr,
    var_names: &[String],
    zero: &C,
    lit_to_c: impl Fn(&ScalarLit) -> Result<C, PolyLowerError>,
    c_to_lit: impl Fn(&C) -> Result<ScalarLit, PolyLowerError>,
) -> Result<(Vec<ScalarLit>, ScalarLit), PolyLowerError> {
    let affine = eval_affine_poly_ring(poly, var_names, zero, &lit_to_c)?;
    let row = affine
        .coeffs
        .iter()
        .map(&c_to_lit)
        .collect::<Result<Vec<_>, _>>()?;
    let rhs = c_to_lit(&affine.constant.neg_ref())?;
    Ok((row, rhs))
}

#[derive(Clone)]
struct RingAffForm<C> {
    coeffs: Vec<C>,
    constant: C,
}

fn eval_affine_poly_ring<C: RingCoeff>(
    poly: &PolyExpr,
    var_names: &[String],
    zero: &C,
    lit_to_c: &impl Fn(&ScalarLit) -> Result<C, PolyLowerError>,
) -> Result<RingAffForm<C>, PolyLowerError> {
    let nvars = var_names.len();
    match poly {
        PolyExpr::Const(s) => Ok(RingAffForm {
            coeffs: vec![zero.zero_like(); nvars],
            constant: lit_to_c(s)?,
        }),
        PolyExpr::StateVar(v) | PolyExpr::ArgVar(v) | PolyExpr::ParamVar(v) => {
            let idx = var_names.iter().position(|n| n == v).ok_or_else(|| {
                PolyLowerError::NonPolynomial(format!("undeclared linear variable `{v}`"))
            })?;
            let mut coeffs = vec![zero.zero_like(); nvars];
            coeffs[idx] = zero.one_like();
            Ok(RingAffForm {
                coeffs,
                constant: zero.zero_like(),
            })
        }
        PolyExpr::Neg(inner) => {
            let f = eval_affine_poly_ring(inner, var_names, zero, lit_to_c)?;
            Ok(RingAffForm {
                coeffs: f.coeffs.iter().map(RingCoeff::neg_ref).collect(),
                constant: f.constant.neg_ref(),
            })
        }
        PolyExpr::Add(a, b) => {
            let fa = eval_affine_poly_ring(a, var_names, zero, lit_to_c)?;
            let fb = eval_affine_poly_ring(b, var_names, zero, lit_to_c)?;
            Ok(RingAffForm {
                coeffs: fa
                    .coeffs
                    .iter()
                    .zip(fb.coeffs.iter())
                    .map(|(x, y)| x.add_ref(y))
                    .collect(),
                constant: fa.constant.add_ref(&fb.constant),
            })
        }
        PolyExpr::Sub(a, b) => {
            let fa = eval_affine_poly_ring(a, var_names, zero, lit_to_c)?;
            let fb = eval_affine_poly_ring(b, var_names, zero, lit_to_c)?;
            Ok(RingAffForm {
                coeffs: fa
                    .coeffs
                    .iter()
                    .zip(fb.coeffs.iter())
                    .map(|(x, y)| x.sub_ref(y))
                    .collect(),
                constant: fa.constant.sub_ref(&fb.constant),
            })
        }
        PolyExpr::Mul(a, b) => {
            let fa = eval_affine_poly_ring(a, var_names, zero, lit_to_c)?;
            let fb = eval_affine_poly_ring(b, var_names, zero, lit_to_c)?;
            if fa.coeffs.iter().all(RingCoeff::coeff_is_zero) {
                Ok(RingAffForm {
                    coeffs: fb.coeffs.iter().map(|c| fa.constant.mul_ref(c)).collect(),
                    constant: fa.constant.mul_ref(&fb.constant),
                })
            } else if fb.coeffs.iter().all(RingCoeff::coeff_is_zero) {
                Ok(RingAffForm {
                    coeffs: fa.coeffs.iter().map(|c| c.mul_ref(&fb.constant)).collect(),
                    constant: fa.constant.mul_ref(&fb.constant),
                })
            } else {
                Err(PolyLowerError::Nonlinear(
                    "nonlinear variable product in affine extraction".to_owned(),
                ))
            }
        }
        PolyExpr::Pow(base, exp) => {
            if *exp == 0 {
                Ok(RingAffForm {
                    coeffs: vec![zero.zero_like(); nvars],
                    constant: zero.one_like(),
                })
            } else if *exp == 1 {
                eval_affine_poly_ring(base, var_names, zero, lit_to_c)
            } else {
                let fb = eval_affine_poly_ring(base, var_names, zero, lit_to_c)?;
                if fb.coeffs.iter().all(RingCoeff::coeff_is_zero) {
                    let mut c = zero.one_like();
                    for _ in 0..*exp {
                        c = c.mul_ref(&fb.constant);
                    }
                    Ok(RingAffForm {
                        coeffs: vec![zero.zero_like(); nvars],
                        constant: c,
                    })
                } else {
                    Err(PolyLowerError::Nonlinear(
                        "nonlinear power in affine extraction".to_owned(),
                    ))
                }
            }
        }
        PolyExpr::Unobserved { slot, .. } => {
            Err(PolyLowerError::Unobserved(BTreeSet::from([slot.clone()])))
        }
    }
}

/// `ScalarLit` を型 `ty`（`Bool` 非零判定含む）の `IrValue` へ変換する。
pub(crate) fn scalar_to_ir_value(lit: &ScalarLit, ty: &ResolvedType) -> Result<IrValue, EvalError> {
    match (lit, ty) {
        (ScalarLit::Z(n), ResolvedType::Bool) => Ok(IrValue::Bool(!n.is_zero())),
        (ScalarLit::Q { num, .. }, ResolvedType::Bool) => Ok(IrValue::Bool(!num.is_zero())),
        (ScalarLit::Fp { value, .. }, ResolvedType::Bool) => Ok(IrValue::Bool(!value.is_zero())),
        (ScalarLit::Z(n), _) => Ok(IrValue::Int(n.clone())),
        (ScalarLit::Q { num, den }, _) => {
            let r = IrRat::try_new(num.clone(), den.clone())
                .ok_or_else(|| EvalError::Invalid("zero denominator in rational".to_owned()))?;
            Ok(IrValue::Rat(r))
        }
        (ScalarLit::Fp { value, modulus }, _) => Ok(IrValue::Fp {
            value: BigInt::from(value.clone()),
            modulus: modulus.clone(),
        }),
    }
}

#[cfg(test)]
mod issue7040_tests {
    use super::*;
    use archsig_ir::TypedExprKind;
    use archsig_lang::check::check_bundle;
    use archsig_lang::parser::{
        archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
        workspace::parse_workspace_file,
    };
    use archsig_lang::span::SourceFile;

    fn build_ir(schema: &str, law: &str, map: &str) -> UnifiedIr {
        let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n";
        let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws.to_owned());
        let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
        let f2 = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
        let f3 = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
        let p_ws = parse_workspace_file(&f0).unwrap();
        let p_sc = parse_schema_file(&f1).unwrap();
        let p_lw = parse_law_file(&f2).unwrap();
        let p_mp = parse_archmap_file(&f3).unwrap();
        let checked =
            check_bundle(vec![f0, f1, f2, f3], &p_ws, &[p_sc], &[p_lw], &[p_mp], None).unwrap();
        archsig_ir::lower_bundle(&checked, None).unwrap()
    }

    #[test]
    fn inline_view_fixed_snapshot_subject_and_shadow_isolation_and_nonaffine_reject() {
        let schema = "schema S version 1 {\n  entity E \"e\" {\n    x: Q \"x\";\n  }\n}\n";
        let law =
            "law L using S {\n  view v_ent(a: E): Q = a.x + 1;\n  view v_sh(k: Q): Q = k + 2;\n}\n";
        let map = "archmap M using S {\n  origin o0 observed via static_analysis @ \"src/a.rs:1\";\n  snapshot v1 by o0 {\n    subject e1: E { x = 5; }\n  }\n}\n";
        let ir = build_ir(schema, law, map);
        let env = PolyLowerEnv {
            ir: &ir,
            snapshot_id: Some("v1"),
            module_name: "L",
            domain: CoeffDomain::Q,
            var_polys: BTreeMap::from([("x".to_owned(), PolyExpr::param("outer_x"))]),
            entity_params: BTreeSet::new(),
            field_vars: BTreeMap::from([(
                ("a".to_owned(), "x".to_owned()),
                PolyExpr::param("outer_a_x"),
            )]),
            post_field_vars: BTreeMap::from([(
                ("a".to_owned(), "x".to_owned()),
                PolyExpr::param("post_a_x"),
            )]),
            arg_vars: BTreeMap::new(),
        };
        // Primed field inside view call inherits post_field_vars
        let call_primed = TypedExpr {
            kind: TypedExprKind::ViewCall {
                view_qname: "L.v_ent".to_owned(),
                args: vec![TypedExpr {
                    kind: TypedExprKind::Var("a".to_owned()),
                    ty: ResolvedType::Entity("S.E".to_owned()),
                }],
            },
            ty: ResolvedType::Q,
        };
        let mut primed_view = ir.visibility_cover.views["L.v_ent"].clone();
        primed_view.body = TypedExpr {
            kind: TypedExprKind::FieldAccess {
                target: Box::new(TypedExpr {
                    kind: TypedExprKind::Var("a".to_owned()),
                    ty: ResolvedType::Entity("S.E".to_owned()),
                }),
                field: "x".to_owned(),
                primed: true,
                owner_type_qname: "S.E".to_owned(),
            },
            ty: ResolvedType::Q,
        };
        let mut ir_with_primed = ir.clone();
        ir_with_primed
            .visibility_cover
            .views
            .insert("L.v_ent".to_owned(), primed_view);
        let env_primed = PolyLowerEnv {
            ir: &ir_with_primed,
            ..env.clone()
        };
        let lowered_primed = expr_to_poly(&call_primed, &env_primed, 0).unwrap();
        assert_eq!(lowered_primed, PolyExpr::param("post_a_x"));

        // Shadowing isolation: calling v_sh(10) must not leak outer `var_polys` or fail
        let call_sh = TypedExpr {
            kind: TypedExprKind::ViewCall {
                view_qname: "L.v_sh".to_owned(),
                args: vec![TypedExpr {
                    kind: TypedExprKind::Int(10.into()),
                    ty: ResolvedType::Q,
                }],
            },
            ty: ResolvedType::Q,
        };
        let lowered_sh = expr_to_poly(&call_sh, &env, 0).unwrap();
        let vo_sh = VarOrder::new(vec![]).unwrap();
        let b_sh = ExprBindings::params_only(&vo_sh);
        let p_sh = Poly::from_expr_q(&lowered_sh, &b_sh).unwrap();
        assert_eq!(p_sh.try_affine_row(0).unwrap().1, Rat::from_int(-12));

        let call_fixed = TypedExpr {
            kind: TypedExprKind::ViewCall {
                view_qname: "L.v_ent".to_owned(),
                args: vec![TypedExpr {
                    kind: TypedExprKind::Var("e1".to_owned()),
                    ty: ResolvedType::Entity("S.E".to_owned()),
                }],
            },
            ty: ResolvedType::Q,
        };
        let lowered = expr_to_poly(&call_fixed, &env, 0).unwrap();
        let vo0 = VarOrder::new(vec![]).unwrap();
        let bindings = ExprBindings::params_only(&vo0);
        let poly = Poly::from_expr_q(&lowered, &bindings).unwrap();
        let (_, neg_c) = poly.try_affine_row(0).unwrap();
        assert_eq!(neg_c, Rat::from_int(-6));

        // try_affine_row must reject x * y (degree 2)
        let xy = PolyExpr::prod(PolyExpr::param("x"), PolyExpr::param("y"));
        let vo = VarOrder::new(vec!["x".to_owned(), "y".to_owned()]).unwrap();
        let b2 = ExprBindings::params_only(&vo);
        let p2 = Poly::from_expr_q(&xy, &b2).unwrap();
        assert!(p2.try_affine_row(2).is_none());

        // Non-Var entity argument in ViewCall must be rejected (no silent empty env + snapshot shadowing)
        let mut ir_with_e1_param = ir.clone();
        ir_with_e1_param.visibility_cover.views.insert(
            "L.v_collide".to_owned(),
            archsig_ir::IrView {
                qname: "L.v_collide".to_owned(),
                module: "L".to_owned(),
                name: "v_collide".to_owned(),
                params: vec![("e1".to_owned(), ResolvedType::Entity("S.E".to_owned()))],
                ret_ty: ResolvedType::Q,
                body: TypedExpr {
                    kind: TypedExprKind::FieldAccess {
                        target: Box::new(TypedExpr {
                            kind: TypedExprKind::Var("e1".to_owned()),
                            ty: ResolvedType::Entity("S.E".to_owned()),
                        }),
                        field: "x".to_owned(),
                        primed: false,
                        owner_type_qname: "S.E".to_owned(),
                    },
                    ty: ResolvedType::Q,
                },
                ..ir.visibility_cover.views["L.v_ent"].clone()
            },
        );
        let env_col = PolyLowerEnv {
            ir: &ir_with_e1_param,
            ..env.clone()
        };
        let bad_non_var = TypedExpr {
            kind: TypedExprKind::ViewCall {
                view_qname: "L.v_collide".to_owned(),
                args: vec![TypedExpr {
                    kind: TypedExprKind::If {
                        cond: Box::new(TypedExpr {
                            kind: TypedExprKind::Bool(true),
                            ty: ResolvedType::Bool,
                        }),
                        then_branch: Box::new(TypedExpr {
                            kind: TypedExprKind::Var("e1".to_owned()),
                            ty: ResolvedType::Entity("S.E".to_owned()),
                        }),
                        else_branch: Box::new(TypedExpr {
                            kind: TypedExprKind::Var("e1".to_owned()),
                            ty: ResolvedType::Entity("S.E".to_owned()),
                        }),
                    },
                    ty: ResolvedType::Entity("S.E".to_owned()),
                }],
            },
            ty: ResolvedType::Q,
        };
        assert!(expr_to_poly(&bad_non_var, &env_col, 0).is_err());

        // Bound entity parameter with missing field mapping must NOT pierce into snapshot subject of same name
        let mut env_bound_missing = env_col.clone();
        env_bound_missing.entity_params.insert("e1".to_owned());
        let access_bound = TypedExpr {
            kind: TypedExprKind::FieldAccess {
                target: Box::new(TypedExpr {
                    kind: TypedExprKind::Var("e1".to_owned()),
                    ty: ResolvedType::Entity("S.E".to_owned()),
                }),
                field: "x".to_owned(),
                primed: false,
                owner_type_qname: "S.E".to_owned(),
            },
            ty: ResolvedType::Q,
        };
        assert!(expr_to_poly(&access_bound, &env_bound_missing, 0).is_err());

        // polyexpr_to_affine_row must return Ok(None) ONLY for degree >= 2 polynomials and
        // preserve AlgebraError (Unobserved, DomainMismatch, etc.) as Err(PolyLowerError).
        assert_eq!(
            polyexpr_to_affine_row(&xy, &b2, &vo, &CoeffDomain::Q).unwrap(),
            None
        );
        let unobs_pe = PolyExpr::unobserved("e1.y", None);
        assert!(matches!(
            polyexpr_to_affine_row(&unobs_pe, &b2, &vo, &CoeffDomain::Q),
            Err(PolyLowerError::Unobserved(ref s)) if s.contains("e1.y")
        ));
        let rat_pe = PolyExpr::constant(ScalarLit::rat(BigInt::from(1), BigInt::from(2)).unwrap());
        assert!(matches!(
            polyexpr_to_affine_row(&rat_pe, &b2, &vo, &CoeffDomain::Z),
            Err(PolyLowerError::UnsupportedCoeffDomain(_))
        ));

        // poly_err_to_solve_outcome must retain SlotKey entries on PolyLowerError::Unobserved.
        let out = crate::solve::lower_expr::poly_err_to_solve_outcome(
            &PolyLowerError::Unobserved(BTreeSet::from(["e1.y".to_owned()])),
            Some("v1"),
            None,
            Vec::new(),
        );
        match out {
            crate::solve::lower::SolveLowerOutcome::Undetermined {
                code,
                missing_slots,
                ..
            } => {
                assert_eq!(code, archsig_ir::UndeterminedCode::UnobservedDependency);
                assert!(missing_slots.contains(&archsig_eval::SlotKey::new("v1", "e1", "y")));
            }
            other => panic!("expected Undetermined outcome, got {other:?}"),
        }
    }
}
