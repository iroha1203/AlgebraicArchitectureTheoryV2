//! 統一 IR 式・不変条件 → SHIGURE `PolyExpr` / `ScalarLit` / アフィン行変換器。

use archsig_ir::{
    BinaryOp, CoeffDomainStats, FieldState, IrValue, IrView, OriginKind, OriginMode, ProvenanceRef,
    TypedExpr, TypedExprKind, UnaryOp, UnifiedIr, collect_typed_coeff_stats,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::poly::Poly;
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
}

impl PolyLowerError {
    pub fn message(&self) -> String {
        match self {
            PolyLowerError::UnsupportedCoeffDomain(s)
            | PolyLowerError::NonPolynomial(s)
            | PolyLowerError::EqualityExpected(s)
            | PolyLowerError::Nonlinear(s) => s.clone(),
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
        collect_typed_coeff_stats(e, &ir.visibility_cover.views, &mut stats, &mut visited_views);
    }
    coeff_domain_from_stats(&stats, "polynomial task").map_err(PolyLowerError::UnsupportedCoeffDomain)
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
            ScalarLit::rat(r.num.clone(), r.den.clone())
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
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinaryOp::And,
            lhs,
            rhs,
        } => {
            let mut out = formula_to_poly_equations(lhs, env)?;
            out.extend(formula_to_poly_equations(rhs, env)?);
            Ok(out)
        }
        TypedExprKind::Binary {
            op: BinaryOp::Eq,
            lhs,
            rhs,
        } => {
            let lp = expr_to_poly(lhs, env, 0)?;
            let rp = expr_to_poly(rhs, env, 0)?;
            Ok(vec![PolyExpr::diff(lp, rp)])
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
                if let Some(sid) = env.snapshot_id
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
        TypedExprKind::Pow { base, exp } => Ok(PolyExpr::pow(expr_to_poly(base, env, depth)?, *exp)),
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

fn inline_view_typed_call(
    v: &IrView,
    args: &[TypedExpr],
    env: &PolyLowerEnv<'_>,
    depth: usize,
) -> Result<PolyExpr, PolyLowerError> {
    if v.params.len() != args.len() {
        return Err(PolyLowerError::NonPolynomial(format!(
            "view `{}` arity mismatch",
            v.qname
        )));
    }
    let mut sub = env.clone();
    sub.module_name = &v.module;
    for ((pname, pty), arg_expr) in v.params.iter().zip(args.iter()) {
        if entity_or_arrow_qname(pty).is_some() {
            if let TypedExprKind::Var(caller_name) = &arg_expr.kind {
                let mut copied = Vec::new();
                for ((ep, f), poly) in &env.field_vars {
                    if ep == caller_name {
                        copied.push(((pname.clone(), f.clone()), poly.clone()));
                    }
                }
                for (k, val) in copied {
                    sub.field_vars.insert(k, val);
                }
            }
        } else {
            let ap = expr_to_poly(arg_expr, env, depth + 1)?;
            sub.var_polys.insert(pname.clone(), ap);
        }
    }
    expr_to_poly(&v.body, &sub, depth + 1)
}

/// 展開済み `Poly<C>` をアフィン形式 `(coeffs, rhs)`（`coeffs · x = rhs`）へ変換する。
pub(crate) fn affine_row_from_poly<C: RingCoeff>(
    poly: &Poly<C>,
    num_vars: usize,
    zero: &C,
) -> (Vec<C>, C) {
    let mut row = vec![zero.zero_like(); num_vars];
    let mut constant = zero.zero_like();
    for (mono, coeff) in poly.terms() {
        if mono.is_one() {
            constant = coeff.clone();
        } else if let Some((idx, _)) = mono.exps().iter().enumerate().find(|(_, e)| **e == 1) {
            row[idx] = coeff.clone();
        }
    }
    (row, constant.neg_ref())
}

/// 展開済み `Poly<C>` 列を一括でアフィン行列と RHS ベクトルへ変換する。
pub(crate) fn polys_to_affine_rows<C: RingCoeff>(
    polys: &[Poly<C>],
    num_vars: usize,
    zero: &C,
) -> (Vec<Vec<C>>, Vec<C>) {
    let mut mat = Vec::with_capacity(polys.len());
    let mut rhs = Vec::with_capacity(polys.len());
    for poly in polys {
        let (row, r) = affine_row_from_poly(poly, num_vars, zero);
        mat.push(row);
        rhs.push(r);
    }
    (mat, rhs)
}

/// `ExprBindings` を用いて `PolyExpr` を `Poly` 経由でアフィン形式へ変換する。
pub(crate) fn polyexpr_to_affine_row(
    pe: &PolyExpr,
    bindings: &ExprBindings,
    var_order: &VarOrder,
    domain: &CoeffDomain,
) -> Option<(Vec<ScalarLit>, ScalarLit)> {
    let n = var_order.len();
    match domain {
        CoeffDomain::Q => {
            let poly = Poly::from_expr_q(pe, bindings).ok()?;
            if !poly.is_affine() {
                return None;
            }
            let (row, c) = affine_row_from_poly(&poly, n, &Rat::zero());
            let row_lits = row
                .into_iter()
                .map(|r| ScalarLit::rat(r.num().clone(), r.den().clone()))
                .collect::<Option<Vec<_>>>()?;
            let c_lit = ScalarLit::rat(c.num().clone(), c.den().clone())?;
            Some((row_lits, c_lit))
        }
        CoeffDomain::Z => {
            let poly = Poly::from_expr_z(pe, bindings).ok()?;
            if !poly.is_affine() {
                return None;
            }
            let (row, c) = affine_row_from_poly(&poly, n, &BigInt::zero());
            Some((row.into_iter().map(ScalarLit::Z).collect(), ScalarLit::Z(c)))
        }
        CoeffDomain::Fp(m) => {
            let poly = Poly::from_expr_fp(pe, bindings, m).ok()?;
            if !poly.is_affine() {
                return None;
            }
            let zero_fp = FpElem::zero(m.clone())?;
            let (row, c) = affine_row_from_poly(&poly, n, &zero_fp);
            let row_lits = row
                .into_iter()
                .map(|fp| ScalarLit::fp(BigInt::from(fp.value().clone()), m.clone()))
                .collect::<Option<Vec<_>>>()?;
            let c_lit = ScalarLit::fp(BigInt::from(c.value().clone()), m.clone())?;
            Some((row_lits, c_lit))
        }
    }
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
                ScalarLit::Q { num, den } => Rat::new(num.clone(), den.clone())
                    .ok_or_else(|| PolyLowerError::UnsupportedCoeffDomain("zero denominator".into())),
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
            let zero_fp = FpElem::zero(m.clone()).ok_or_else(|| {
                PolyLowerError::UnsupportedCoeffDomain(format!("invalid Fp({m}) modulus"))
            })?;
            eval_affine_to_lits(
                poly,
                var_names,
                &zero_fp,
                |s| match s {
                    ScalarLit::Fp { value, modulus } if modulus == m => {
                        FpElem::new(BigInt::from(value.clone()), m.clone()).ok_or_else(|| {
                            PolyLowerError::UnsupportedCoeffDomain("invalid Fp literal".into())
                        })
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
                    coeffs: fb
                        .coeffs
                        .iter()
                        .map(|c| fa.constant.mul_ref(c))
                        .collect(),
                    constant: fa.constant.mul_ref(&fb.constant),
                })
            } else if fb.coeffs.iter().all(RingCoeff::coeff_is_zero) {
                Ok(RingAffForm {
                    coeffs: fa
                        .coeffs
                        .iter()
                        .map(|c| c.mul_ref(&fb.constant))
                        .collect(),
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
        PolyExpr::Unobserved { slot, .. } => Err(PolyLowerError::Unobserved(BTreeSet::from([
            slot.clone(),
        ]))),
    }
}
