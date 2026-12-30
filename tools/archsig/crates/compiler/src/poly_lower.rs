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
use archsig_shigure::ir::provenance::SourceRef;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

const MAX_VIEW_INLINE_DEPTH: usize = 64;
const MAX_POLY_LOWER_STEPS: usize = 200_000;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ViewCallCacheKey {
    ir_ptr: usize,
    snapshot_id: Option<String>,
    domain: CoeffDomain,
    view_qname: String,
    field_vars: Vec<((String, String), PolyExpr)>,
    post_field_vars: Vec<((String, String), PolyExpr)>,
    var_polys: Vec<(String, PolyExpr)>,
}

#[derive(Default)]
struct PolyLowerSession {
    depth: usize,
    steps: usize,
    view_cache: HashMap<ViewCallCacheKey, PolyExpr>,
}

thread_local! {
    static POLY_LOWER_SESSION: RefCell<PolyLowerSession> = RefCell::new(PolyLowerSession::default());
}

struct PolyLowerGuard;

impl PolyLowerGuard {
    fn enter() -> Self {
        POLY_LOWER_SESSION.with(|s| {
            let mut st = s.borrow_mut();
            if st.depth == 0 {
                st.steps = 0;
                st.view_cache.clear();
            }
            st.depth += 1;
        });
        Self
    }
}

impl Drop for PolyLowerGuard {
    fn drop(&mut self) {
        POLY_LOWER_SESSION.with(|s| {
            let mut st = s.borrow_mut();
            st.depth = st.depth.saturating_sub(1);
            if st.depth == 0 {
                st.steps = 0;
                st.view_cache.clear();
            }
        });
    }
}

fn tick_poly_lower_step(context: &str) -> Result<(), PolyLowerError> {
    if let Some(signal) = archsig_shigure::control::is_cancelled() {
        return Err(PolyLowerError::Cancelled {
            signal,
            detail: format!("{context} interrupted ({})", signal.wire()),
        });
    }
    let observed = POLY_LOWER_SESSION.with(|s| {
        let mut st = s.borrow_mut();
        st.steps = st.steps.saturating_add(1);
        st.steps
    });
    if observed > MAX_POLY_LOWER_STEPS {
        return Err(PolyLowerError::resource_limit(
            ResourceLimitInfo::new(
                "max_poly_lower_steps",
                MAX_POLY_LOWER_STEPS as u64,
                observed as u64,
            ),
            format!(
                "{context}: polynomial lowering step count {observed} exceeds limit ({MAX_POLY_LOWER_STEPS})"
            ),
        ));
    }
    Ok(())
}

fn active_max_bigint_bits() -> u64 {
    archsig_shigure::control::limit_get(|l| l.max_bigint_bits)
}

fn check_bigint_bits(value: &BigInt, context: &str) -> Result<(), PolyLowerError> {
    let max_bits = active_max_bigint_bits();
    archsig_common::limits::check_bigint_bits(value, max_bits).map_err(|bits| {
        PolyLowerError::resource_limit(
            ResourceLimitInfo::new("max_bigint_bits", max_bits, bits),
            format!("{context}: BigInt bit length {bits} exceeds limit ({max_bits})"),
        )
    })
}

pub(crate) fn check_scalar_lit_bits(lit: &ScalarLit, context: &str) -> Result<(), PolyLowerError> {
    match lit {
        ScalarLit::Z(n) => check_bigint_bits(n, context),
        ScalarLit::Q { num, den } => {
            check_bigint_bits(num, context)?;
            check_bigint_bits(den, context)
        }
        ScalarLit::Fp { value, modulus } => {
            let max_bits = active_max_bigint_bits();
            let bits = value.bits().max(modulus.bits());
            if bits > max_bits {
                return Err(PolyLowerError::resource_limit(
                    ResourceLimitInfo::new("max_bigint_bits", max_bits, bits),
                    format!("{context}: Fp bit length {bits} exceeds limit ({max_bits})"),
                ));
            }
            Ok(())
        }
    }
}

/// `Z` 乗算の事前ビット長検査（非零なら `bits(a * b) >= bits(a) + bits(b) - 1`）。
fn check_z_mul_bits_pre(a: &BigInt, b: &BigInt, context: &str) -> Result<(), PolyLowerError> {
    let max_bits = active_max_bigint_bits();
    archsig_common::limits::check_mul_bits_lower_bound(a, b, max_bits).map_err(|lower_bound| {
        PolyLowerError::resource_limit(
            ResourceLimitInfo::new("max_bigint_bits", max_bits, lower_bound),
            format!(
                "{context}: BigInt multiplication estimated bit length {lower_bound} exceeds limit ({max_bits})"
            ),
        )
    })
}

/// `Q` 中間乗算の事前ビット長検査（約分による縮退を許容するため `2 * max_bits` を中間ガードとする）。
fn check_q_intermediate_mul_bits_pre(
    a: &BigInt,
    b: &BigInt,
    context: &str,
) -> Result<(), PolyLowerError> {
    let max_bits = active_max_bigint_bits();
    archsig_common::limits::check_mul_bits_intermediate_bound(a, b, max_bits).map_err(|est| {
        PolyLowerError::resource_limit(
            ResourceLimitInfo::new("max_bigint_bits", max_bits, est),
            format!(
                "{context}: rational intermediate product estimated bit length {est} exceeds limit ({max_bits})"
            ),
        )
    })
}

pub(crate) fn fold_neg_const(lit: &ScalarLit) -> Result<ScalarLit, PolyLowerError> {
    let res = match lit {
        ScalarLit::Z(n) => ScalarLit::Z(-n),
        ScalarLit::Q { num, den } => ScalarLit::Q {
            num: -num,
            den: den.clone(),
        },
        ScalarLit::Fp { value, modulus } => {
            let neg = -BigInt::from(value.clone());
            ScalarLit::fp(neg, modulus.clone()).ok_or_else(|| {
                PolyLowerError::UnsupportedCoeffDomain("invalid Fp modulus".to_owned())
            })?
        }
    };
    check_scalar_lit_bits(&res, "poly_lower const neg")?;
    Ok(res)
}

pub(crate) fn fold_add_sub_const(
    a: &ScalarLit,
    b: &ScalarLit,
    is_sub: bool,
) -> Result<ScalarLit, PolyLowerError> {
    let ctx = if is_sub {
        "poly_lower const sub"
    } else {
        "poly_lower const add"
    };
    let res = match (a, b) {
        (ScalarLit::Z(x), ScalarLit::Z(y)) => {
            let v = if is_sub { x - y } else { x + y };
            ScalarLit::Z(v)
        }
        (ScalarLit::Q { num: n1, den: d1 }, ScalarLit::Q { num: n2, den: d2 }) => {
            check_q_intermediate_mul_bits_pre(n1, d2, ctx)?;
            check_q_intermediate_mul_bits_pre(n2, d1, ctx)?;
            check_q_intermediate_mul_bits_pre(d1, d2, ctx)?;
            let lhs = n1 * d2;
            let rhs = n2 * d1;
            let num = if is_sub { lhs - rhs } else { lhs + rhs };
            let den = d1 * d2;
            ScalarLit::rat(num, den).ok_or_else(|| {
                PolyLowerError::UnsupportedCoeffDomain("zero denominator".to_owned())
            })?
        }
        (
            ScalarLit::Fp {
                value: v1,
                modulus: m1,
            },
            ScalarLit::Fp {
                value: v2,
                modulus: m2,
            },
        ) if m1 == m2 => {
            let x = BigInt::from(v1.clone());
            let y = BigInt::from(v2.clone());
            let v = if is_sub { x - y } else { x + y };
            ScalarLit::fp(v, m1.clone()).ok_or_else(|| {
                PolyLowerError::UnsupportedCoeffDomain("invalid Fp modulus".to_owned())
            })?
        }
        _ => {
            return Err(PolyLowerError::UnsupportedCoeffDomain(format!(
                "coefficient domain mismatch in constant folding: `{a}` vs `{b}`"
            )));
        }
    };
    check_scalar_lit_bits(&res, ctx)?;
    Ok(res)
}

pub(crate) fn fold_mul_const(a: &ScalarLit, b: &ScalarLit) -> Result<ScalarLit, PolyLowerError> {
    let ctx = "poly_lower const mul";
    let res = match (a, b) {
        (ScalarLit::Z(x), ScalarLit::Z(y)) => {
            check_z_mul_bits_pre(x, y, ctx)?;
            ScalarLit::Z(x * y)
        }
        (ScalarLit::Q { num: n1, den: d1 }, ScalarLit::Q { num: n2, den: d2 }) => {
            check_q_intermediate_mul_bits_pre(n1, n2, ctx)?;
            check_q_intermediate_mul_bits_pre(d1, d2, ctx)?;
            ScalarLit::rat(n1 * n2, d1 * d2).ok_or_else(|| {
                PolyLowerError::UnsupportedCoeffDomain("zero denominator".to_owned())
            })?
        }
        (
            ScalarLit::Fp {
                value: v1,
                modulus: m1,
            },
            ScalarLit::Fp {
                value: v2,
                modulus: m2,
            },
        ) if m1 == m2 => {
            check_scalar_lit_bits(a, ctx)?;
            check_scalar_lit_bits(b, ctx)?;
            let prod = BigInt::from(v1 * v2);
            ScalarLit::fp(prod, m1.clone()).ok_or_else(|| {
                PolyLowerError::UnsupportedCoeffDomain("invalid Fp modulus".to_owned())
            })?
        }
        _ => {
            return Err(PolyLowerError::UnsupportedCoeffDomain(format!(
                "coefficient domain mismatch in constant folding: `{a}` vs `{b}`"
            )));
        }
    };
    check_scalar_lit_bits(&res, ctx)?;
    Ok(res)
}

pub(crate) fn fold_pow_const(base: &ScalarLit, exp: u32) -> Result<ScalarLit, PolyLowerError> {
    let one = match base {
        ScalarLit::Z(_) => ScalarLit::Z(BigInt::one()),
        ScalarLit::Q { .. } => ScalarLit::Q {
            num: BigInt::one(),
            den: BigInt::one(),
        },
        ScalarLit::Fp { modulus, .. } => {
            ScalarLit::fp(BigInt::one(), modulus.clone()).ok_or_else(|| {
                PolyLowerError::UnsupportedCoeffDomain("invalid Fp modulus".to_owned())
            })?
        }
    };
    if exp == 0 {
        return Ok(one);
    }
    if exp == 1 {
        check_scalar_lit_bits(base, "poly_lower const pow")?;
        return Ok(base.clone());
    }
    let _guard = PolyLowerGuard::enter();
    let mut acc = one;
    let mut cur = base.clone();
    let mut k = exp;
    while k > 0 {
        tick_poly_lower_step("poly_lower const pow")?;
        if k & 1 == 1 {
            acc = fold_mul_const(&acc, &cur)?;
        }
        k >>= 1;
        if k > 0 {
            cur = fold_mul_const(&cur, &cur)?;
        }
    }
    Ok(acc)
}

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
        (_, OriginKind::StaticAnalysis) => OriginKind::StaticAnalysis,
        (_, OriginKind::RuntimeObservation) => OriginKind::RuntimeObservation,
        (OriginMode::Proposed, _) | (_, OriginKind::LlmCandidate) => OriginKind::LlmCandidate,
        (_, OriginKind::HumanAdopted) => OriginKind::HumanAdopted,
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

/// スキーマ型 `field_ty` と計算係数環 `domain` の双方を検証した上で `IrValue` を `ScalarLit` へ変換する。
/// `ResolvedType::Z` の値を `CoeffDomain::Q` へ暗黙昇格することは一切許さない。
pub fn scalar_from_typed_ir_value(
    value: &IrValue,
    field_ty: &ResolvedType,
    domain: &CoeffDomain,
) -> Option<ScalarLit> {
    match (value, field_ty, domain) {
        (IrValue::Int(n), ResolvedType::Z, CoeffDomain::Z) => Some(ScalarLit::int(n.clone())),
        (IrValue::Int(n), ResolvedType::Q | ResolvedType::Z, CoeffDomain::Q) => {
            ScalarLit::rat(n.clone(), 1)
        }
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

/// `IrValue::Bool` を `0`/`1` へ写像した上で `scalar_from_typed_ir_value` を適用する共通変換。
pub(crate) fn scalar_from_value_or_bool(
    val: &IrValue,
    ty: &ResolvedType,
    domain: &CoeffDomain,
) -> Option<ScalarLit> {
    if matches!(ty, ResolvedType::Bool)
        && let IrValue::Bool(b) = val
    {
        return int_to_scalar(&i64::from(*b).into(), domain).ok();
    }
    scalar_from_typed_ir_value(val, ty, domain)
}

/// `PolyExpr` 内で参照されている全状態変数名（`PolyExpr::StateVar(v)`）を収集する（共有 DAG 上で O(|V|) 反復走査）。
pub fn collect_poly_state_vars(poly: &PolyExpr, out: &mut BTreeSet<String>) {
    let mut stack = vec![poly];
    let mut seen: HashSet<usize> = HashSet::new();
    while let Some(node) = stack.pop() {
        if !seen.insert(node as *const PolyExpr as usize) {
            continue;
        }
        match node {
            PolyExpr::StateVar(v) => {
                out.insert(v.clone());
            }
            PolyExpr::Neg(a) | PolyExpr::Pow(a, _) => stack.push(a),
            PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) | PolyExpr::Mul(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            PolyExpr::Const(_)
            | PolyExpr::ArgVar(_)
            | PolyExpr::ParamVar(_)
            | PolyExpr::Unobserved { .. } => {}
        }
    }
}

/// 論理式（等式の連言 `a == b and ...`）を `p_i = 0` 多項式残差列へ分解する。
pub fn formula_to_poly_equations(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
) -> Result<Vec<PolyExpr>, PolyLowerError> {
    let _guard = PolyLowerGuard::enter();
    formula_to_poly_equations_depth(expr, env, 0)
}

fn formula_to_poly_equations_depth(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
    depth: usize,
) -> Result<Vec<PolyExpr>, PolyLowerError> {
    tick_poly_lower_step("formula_to_poly_equations")?;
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
    let _guard = PolyLowerGuard::enter();
    expr_to_poly_inner(expr, env, depth)
}

fn expr_to_poly_inner(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
    depth: usize,
) -> Result<PolyExpr, PolyLowerError> {
    tick_poly_lower_step("expr_to_poly")?;
    if depth >= MAX_VIEW_INLINE_DEPTH {
        return Err(PolyLowerError::NonPolynomial(
            "view expansion depth exceeded".to_owned(),
        ));
    }
    match &expr.kind {
        TypedExprKind::Int(n) => {
            let lit = int_to_scalar(n, &env.domain)?;
            check_scalar_lit_bits(&lit, "expr_to_poly int")?;
            Ok(PolyExpr::constant(lit))
        }
        TypedExprKind::Rat { num, den } => {
            if !matches!(env.domain, CoeffDomain::Q) {
                return Err(PolyLowerError::UnsupportedCoeffDomain(format!(
                    "rational literal requires Q domain, found {}",
                    env.domain
                )));
            }
            let lit = ScalarLit::rat(num.clone(), den.clone())
                .ok_or_else(|| PolyLowerError::UnsupportedCoeffDomain("zero denominator".into()))?;
            check_scalar_lit_bits(&lit, "expr_to_poly rat")?;
            Ok(PolyExpr::constant(lit))
        }
        TypedExprKind::Fp { value, modulus } => {
            if env.domain != CoeffDomain::Fp(modulus.clone()) {
                return Err(PolyLowerError::UnsupportedCoeffDomain(format!(
                    "Fp({}) literal mismatches {}",
                    modulus, env.domain
                )));
            }
            let lit = ScalarLit::fp(value.clone(), modulus.clone()).ok_or_else(|| {
                PolyLowerError::UnsupportedCoeffDomain("invalid Fp literal".into())
            })?;
            check_scalar_lit_bits(&lit, "expr_to_poly fp")?;
            Ok(PolyExpr::constant(lit))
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
            if matches!(target.kind, TypedExprKind::FieldAccess { .. })
                && let Some(sid) = env.snapshot_id
                && let Some(snap) = env.ir.object_model.snapshots.get(sid)
                && let Some(target_sid) = resolve_ref_chain_subject(target, snap, env, 0)?
            {
                if *primed
                    && let Some(pv) = env
                        .post_field_vars
                        .get(&(target_sid.clone(), field.clone()))
                {
                    return Ok(pv.clone());
                }
                if let Some(pv) = env.field_vars.get(&(target_sid.clone(), field.clone())) {
                    return Ok(pv.clone());
                }
                if let Some(subj) = snap.subjects.get(&target_sid) {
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
        } => {
            let ip = expr_to_poly_inner(inner, env, depth)?;
            if let PolyExpr::Const(ref c) = ip {
                Ok(PolyExpr::constant(fold_neg_const(c)?))
            } else {
                Ok(PolyExpr::negate(ip))
            }
        }
        TypedExprKind::Pow { base, exp } => {
            let bp = expr_to_poly_inner(base, env, depth)?;
            if let PolyExpr::Const(ref c) = bp {
                Ok(PolyExpr::constant(fold_pow_const(c, *exp)?))
            } else {
                Ok(PolyExpr::pow(bp, *exp))
            }
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            let lp = expr_to_poly_inner(lhs, env, depth)?;
            let rp = expr_to_poly_inner(rhs, env, depth)?;
            match op {
                BinaryOp::Add => match (&lp, &rp) {
                    (PolyExpr::Const(a), PolyExpr::Const(b)) => {
                        Ok(PolyExpr::constant(fold_add_sub_const(a, b, false)?))
                    }
                    _ => Ok(PolyExpr::sum(lp, rp)),
                },
                BinaryOp::Sub => match (&lp, &rp) {
                    (PolyExpr::Const(a), PolyExpr::Const(b)) => {
                        Ok(PolyExpr::constant(fold_add_sub_const(a, b, true)?))
                    }
                    _ => Ok(PolyExpr::diff(lp, rp)),
                },
                BinaryOp::Mul => match (&lp, &rp) {
                    (PolyExpr::Const(a), PolyExpr::Const(b)) => {
                        Ok(PolyExpr::constant(fold_mul_const(a, b)?))
                    }
                    _ => Ok(PolyExpr::prod(lp, rp)),
                },
                _ => Err(PolyLowerError::NonPolynomial(format!(
                    "operator `{op:?}` is not a polynomial ring operator"
                ))),
            }
        }
        TypedExprKind::Let { name, value, body } => {
            let vp = expr_to_poly_inner(value, env, depth)?;
            let mut next = env.clone();
            next.var_polys.insert(name.clone(), vp);
            expr_to_poly_inner(body, &next, depth)
        }
        _ => Err(PolyLowerError::NonPolynomial(
            "non-polynomial expression construct".to_owned(),
        )),
    }
}

const MAX_REF_CHAIN_DEPTH: usize = 8;

fn resolve_ref_chain_subject(
    expr: &TypedExpr,
    snap: &archsig_ir::IrSnapshot,
    env: &PolyLowerEnv<'_>,
    depth: usize,
) -> Result<Option<String>, PolyLowerError> {
    if depth > MAX_REF_CHAIN_DEPTH {
        return Err(PolyLowerError::NonPolynomial(format!(
            "Ref<E> field access chain exceeded maximum depth {MAX_REF_CHAIN_DEPTH}"
        )));
    }
    match &expr.kind {
        TypedExprKind::Var(name) => {
            if snap.subjects.contains_key(name) {
                return Ok(Some(name.clone()));
            }
            for ((p, _), pe) in env.field_vars.iter().chain(env.post_field_vars.iter()) {
                if p == name {
                    let var_name = match pe {
                        PolyExpr::StateVar(v) | PolyExpr::ParamVar(v) => Some(v.as_str()),
                        _ => None,
                    };
                    if let Some(v) = var_name
                        && let Some((prefix, _)) = v.split_once('.')
                        && snap.subjects.contains_key(prefix)
                    {
                        return Ok(Some(prefix.to_owned()));
                    }
                }
            }
            if let Some(tq) = expr.ty.target_qname() {
                let matches: Vec<&String> = snap
                    .subjects
                    .iter()
                    .filter(|(_, s)| crate::inv_support::entity_matches_qname(&s.type_qname, tq))
                    .map(|(id, _)| id)
                    .collect();
                if matches.len() == 1 {
                    return Ok(Some(matches[0].clone()));
                }
            }
            Ok(None)
        }
        TypedExprKind::FieldAccess { target, field, .. } => {
            let Some(parent_sid) = resolve_ref_chain_subject(target, snap, env, depth + 1)? else {
                return Ok(None);
            };
            let Some(parent_subj) = snap.subjects.get(&parent_sid) else {
                return Ok(None);
            };
            match parent_subj.fields.get(field) {
                Some(FieldState::Known {
                    value: IrValue::SubjectRef { subject, .. } | IrValue::SelfSubjectRef(subject),
                    ..
                }) => Ok(Some(subject.clone())),
                Some(FieldState::Known {
                    value: IrValue::Some(inner),
                    ..
                }) => match inner.as_ref() {
                    IrValue::SubjectRef { subject, .. } | IrValue::SelfSubjectRef(subject) => {
                        Ok(Some(subject.clone()))
                    }
                    _ => Ok(None),
                },
                _ => Ok(None),
            }
        }
        _ => Ok(None),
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
        domain: env.domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: BTreeSet::new(),
        field_vars: BTreeMap::new(),
        post_field_vars: BTreeMap::new(),
        arg_vars: BTreeMap::new(),
    };
    for ((pname, pty), arg_expr) in v.params.iter().zip(args.iter()) {
        if pty.target_qname().is_some() {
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
    let key = ViewCallCacheKey {
        ir_ptr: env.ir as *const UnifiedIr as usize,
        snapshot_id: env.snapshot_id.map(str::to_owned),
        domain: env.domain.clone(),
        view_qname: v.qname.clone(),
        field_vars: sub
            .field_vars
            .iter()
            .map(|(k, val)| (k.clone(), val.clone()))
            .collect(),
        post_field_vars: sub
            .post_field_vars
            .iter()
            .map(|(k, val)| (k.clone(), val.clone()))
            .collect(),
        var_polys: sub
            .var_polys
            .iter()
            .map(|(k, val)| (k.clone(), val.clone()))
            .collect(),
    };
    if let Some(cached) = POLY_LOWER_SESSION.with(|s| s.borrow().view_cache.get(&key).cloned()) {
        return Ok(cached);
    }
    let lowered = expr_to_poly_inner(&v.body, &sub, depth + 1)?;
    POLY_LOWER_SESSION.with(|s| {
        s.borrow_mut().view_cache.insert(key, lowered.clone());
    });
    Ok(lowered)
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
    let _guard = PolyLowerGuard::enter();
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
            false,
            false,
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
            false,
            true,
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
                true,
                false,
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
    is_fp: bool,
    is_q: bool,
    lit_to_c: impl Fn(&ScalarLit) -> Result<C, PolyLowerError>,
    c_to_lit: impl Fn(&C) -> Result<ScalarLit, PolyLowerError>,
) -> Result<(Vec<ScalarLit>, ScalarLit), PolyLowerError> {
    let affine = eval_affine_poly_ring(poly, var_names, zero, is_fp, is_q, &lit_to_c)?;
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

fn check_ring_coeff_bits<C: RingCoeff>(c: &C, context: &str) -> Result<(), PolyLowerError> {
    let max_bits = active_max_bigint_bits();
    let bits = c.coeff_max_bits();
    if bits > max_bits {
        return Err(PolyLowerError::resource_limit(
            ResourceLimitInfo::new("max_bigint_bits", max_bits, bits),
            format!("{context}: scalar bit length {bits} exceeds limit ({max_bits})"),
        ));
    }
    Ok(())
}

fn checked_ring_mul<C: RingCoeff>(
    a: &C,
    b: &C,
    is_fp: bool,
    is_q: bool,
    context: &str,
) -> Result<C, PolyLowerError> {
    if !is_fp && !a.coeff_is_zero() && !b.coeff_is_zero() {
        let max_bits = active_max_bigint_bits();
        let ab = a.coeff_max_bits();
        let bb = b.coeff_max_bits();
        if is_q {
            let est = ab.saturating_add(bb);
            if est > max_bits.saturating_mul(2) {
                return Err(PolyLowerError::resource_limit(
                    ResourceLimitInfo::new("max_bigint_bits", max_bits, est),
                    format!(
                        "{context}: rational multiplication estimated bit length {est} exceeds limit ({max_bits})"
                    ),
                ));
            }
        } else {
            let lower_bound = ab.saturating_add(bb).saturating_sub(1);
            if lower_bound > max_bits {
                return Err(PolyLowerError::resource_limit(
                    ResourceLimitInfo::new("max_bigint_bits", max_bits, lower_bound),
                    format!(
                        "{context}: BigInt multiplication estimated bit length {lower_bound} exceeds limit ({max_bits})"
                    ),
                ));
            }
        }
    }
    let res = a.mul_ref(b);
    check_ring_coeff_bits(&res, context)?;
    Ok(res)
}

fn eval_affine_poly_ring<C: RingCoeff>(
    poly: &PolyExpr,
    var_names: &[String],
    zero: &C,
    is_fp: bool,
    is_q: bool,
    lit_to_c: &impl Fn(&ScalarLit) -> Result<C, PolyLowerError>,
) -> Result<RingAffForm<C>, PolyLowerError> {
    enum AffFrame<'a> {
        Visit(&'a PolyExpr),
        Memoize(usize),
        Neg,
        Add,
        Sub,
        Mul,
        Pow(u32),
    }

    let nvars = var_names.len();
    let var_index: HashMap<&str, usize> = var_names
        .iter()
        .enumerate()
        .map(|(i, n)| (n.as_str(), i))
        .collect();
    let mut work = vec![AffFrame::Visit(poly)];
    let mut vals: Vec<RingAffForm<C>> = Vec::new();
    let mut memo: HashMap<usize, RingAffForm<C>> = HashMap::new();

    while let Some(frame) = work.pop() {
        match frame {
            AffFrame::Visit(node) => {
                tick_poly_lower_step("eval_affine_poly_ring")?;
                match node {
                    PolyExpr::Const(s) => {
                        let c = lit_to_c(s)?;
                        check_ring_coeff_bits(&c, "eval_affine_poly_ring const")?;
                        vals.push(RingAffForm {
                            coeffs: vec![zero.zero_like(); nvars],
                            constant: c,
                        });
                    }
                    PolyExpr::StateVar(v) | PolyExpr::ArgVar(v) | PolyExpr::ParamVar(v) => {
                        let idx = *var_index.get(v.as_str()).ok_or_else(|| {
                            PolyLowerError::NonPolynomial(format!(
                                "undeclared linear variable `{v}`"
                            ))
                        })?;
                        let mut coeffs = vec![zero.zero_like(); nvars];
                        coeffs[idx] = zero.one_like();
                        vals.push(RingAffForm {
                            coeffs,
                            constant: zero.zero_like(),
                        });
                    }
                    PolyExpr::Unobserved { slot, .. } => {
                        return Err(PolyLowerError::Unobserved(BTreeSet::from([slot.clone()])));
                    }
                    PolyExpr::Neg(inner) => {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(cached) = memo.get(&ptr) {
                            vals.push(cached.clone());
                        } else {
                            work.push(AffFrame::Memoize(ptr));
                            work.push(AffFrame::Neg);
                            work.push(AffFrame::Visit(inner));
                        }
                    }
                    PolyExpr::Add(a, b) => {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(cached) = memo.get(&ptr) {
                            vals.push(cached.clone());
                        } else {
                            work.push(AffFrame::Memoize(ptr));
                            work.push(AffFrame::Add);
                            work.push(AffFrame::Visit(b));
                            work.push(AffFrame::Visit(a));
                        }
                    }
                    PolyExpr::Sub(a, b) => {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(cached) = memo.get(&ptr) {
                            vals.push(cached.clone());
                        } else {
                            work.push(AffFrame::Memoize(ptr));
                            work.push(AffFrame::Sub);
                            work.push(AffFrame::Visit(b));
                            work.push(AffFrame::Visit(a));
                        }
                    }
                    PolyExpr::Mul(a, b) => {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(cached) = memo.get(&ptr) {
                            vals.push(cached.clone());
                        } else {
                            work.push(AffFrame::Memoize(ptr));
                            work.push(AffFrame::Mul);
                            work.push(AffFrame::Visit(b));
                            work.push(AffFrame::Visit(a));
                        }
                    }
                    PolyExpr::Pow(base, exp) => {
                        if *exp == 0 {
                            vals.push(RingAffForm {
                                coeffs: vec![zero.zero_like(); nvars],
                                constant: zero.one_like(),
                            });
                        } else if *exp == 1 {
                            work.push(AffFrame::Visit(base));
                        } else {
                            let ptr = node as *const PolyExpr as usize;
                            if let Some(cached) = memo.get(&ptr) {
                                vals.push(cached.clone());
                            } else {
                                work.push(AffFrame::Memoize(ptr));
                                work.push(AffFrame::Pow(*exp));
                                work.push(AffFrame::Visit(base));
                            }
                        }
                    }
                }
            }
            AffFrame::Memoize(ptr) => {
                if let Some(top) = vals.last() {
                    memo.insert(ptr, top.clone());
                }
            }
            AffFrame::Neg => {
                let f = vals.pop().expect("affine neg");
                vals.push(RingAffForm {
                    coeffs: f.coeffs.iter().map(RingCoeff::neg_ref).collect(),
                    constant: f.constant.neg_ref(),
                });
            }
            AffFrame::Add => {
                let fb = vals.pop().expect("affine add rhs");
                let fa = vals.pop().expect("affine add lhs");
                let mut coeffs = Vec::with_capacity(nvars);
                for (x, y) in fa.coeffs.iter().zip(fb.coeffs.iter()) {
                    let s = x.add_ref(y);
                    check_ring_coeff_bits(&s, "eval_affine_poly_ring add")?;
                    coeffs.push(s);
                }
                let constant = fa.constant.add_ref(&fb.constant);
                check_ring_coeff_bits(&constant, "eval_affine_poly_ring add")?;
                vals.push(RingAffForm { coeffs, constant });
            }
            AffFrame::Sub => {
                let fb = vals.pop().expect("affine sub rhs");
                let fa = vals.pop().expect("affine sub lhs");
                let mut coeffs = Vec::with_capacity(nvars);
                for (x, y) in fa.coeffs.iter().zip(fb.coeffs.iter()) {
                    let s = x.sub_ref(y);
                    check_ring_coeff_bits(&s, "eval_affine_poly_ring sub")?;
                    coeffs.push(s);
                }
                let constant = fa.constant.sub_ref(&fb.constant);
                check_ring_coeff_bits(&constant, "eval_affine_poly_ring sub")?;
                vals.push(RingAffForm { coeffs, constant });
            }
            AffFrame::Mul => {
                let fb = vals.pop().expect("affine mul rhs");
                let fa = vals.pop().expect("affine mul lhs");
                if fa.coeffs.iter().all(RingCoeff::coeff_is_zero) {
                    let mut coeffs = Vec::with_capacity(nvars);
                    for c in &fb.coeffs {
                        coeffs.push(checked_ring_mul(
                            &fa.constant,
                            c,
                            is_fp,
                            is_q,
                            "eval_affine_poly_ring mul",
                        )?);
                    }
                    let constant = checked_ring_mul(
                        &fa.constant,
                        &fb.constant,
                        is_fp,
                        is_q,
                        "eval_affine_poly_ring mul",
                    )?;
                    vals.push(RingAffForm { coeffs, constant });
                } else if fb.coeffs.iter().all(RingCoeff::coeff_is_zero) {
                    let mut coeffs = Vec::with_capacity(nvars);
                    for c in &fa.coeffs {
                        coeffs.push(checked_ring_mul(
                            c,
                            &fb.constant,
                            is_fp,
                            is_q,
                            "eval_affine_poly_ring mul",
                        )?);
                    }
                    let constant = checked_ring_mul(
                        &fa.constant,
                        &fb.constant,
                        is_fp,
                        is_q,
                        "eval_affine_poly_ring mul",
                    )?;
                    vals.push(RingAffForm { coeffs, constant });
                } else {
                    return Err(PolyLowerError::Nonlinear(
                        "nonlinear variable product in affine extraction".to_owned(),
                    ));
                }
            }
            AffFrame::Pow(exp) => {
                let fb = vals.pop().expect("affine pow");
                if fb.coeffs.iter().all(RingCoeff::coeff_is_zero) {
                    let mut acc = zero.one_like();
                    let mut base = fb.constant;
                    let mut k = exp;
                    while k > 0 {
                        tick_poly_lower_step("eval_affine_poly_ring pow")?;
                        if k & 1 == 1 {
                            acc = checked_ring_mul(
                                &acc,
                                &base,
                                is_fp,
                                is_q,
                                "eval_affine_poly_ring pow",
                            )?;
                        }
                        k >>= 1;
                        if k > 0 {
                            base = checked_ring_mul(
                                &base,
                                &base,
                                is_fp,
                                is_q,
                                "eval_affine_poly_ring pow",
                            )?;
                        }
                    }
                    vals.push(RingAffForm {
                        coeffs: vec![zero.zero_like(); nvars],
                        constant: acc,
                    });
                } else {
                    return Err(PolyLowerError::Nonlinear(
                        "nonlinear power in affine extraction".to_owned(),
                    ));
                }
            }
        }
    }

    vals.pop()
        .ok_or_else(|| PolyLowerError::NonPolynomial("empty affine evaluation".to_owned()))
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

/// `ScalarLit` を型 `ty`（`Bool` および有限 0 引数 `data` 列挙型を含む）の `IrValue` へ復元する。
pub(crate) fn scalar_to_ir_value_in_ir(
    ir: &UnifiedIr,
    lit: &ScalarLit,
    ty: &ResolvedType,
) -> Result<IrValue, EvalError> {
    if let ResolvedType::Data(dq) = ty
        && let Some(dt) = ir.object_model.data_types.get(dq)
        && !dt.ctors.is_empty()
        && dt.ctors.iter().all(|c| c.args.is_empty())
    {
        let idx_opt: Option<usize> = match lit {
            ScalarLit::Z(n) => usize::try_from(n).ok(),
            ScalarLit::Q { num, den } if den == &BigInt::from(1) => usize::try_from(num).ok(),
            ScalarLit::Fp { value, .. } => usize::try_from(value).ok(),
            _ => None,
        };
        let Some(idx) = idx_opt.filter(|&i| i < dt.ctors.len()) else {
            return Err(EvalError::Invalid(format!(
                "out-of-range enum index `{lit}` for finite data type `{dq}`"
            )));
        };
        return Ok(IrValue::Ctor {
            path: dt.ctors[idx].qname.clone(),
            args: Vec::new(),
        });
    }
    scalar_to_ir_value(lit, ty)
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

    #[test]
    fn issue7086_constant_squaring_hits_max_bigint_bits_without_oom() {
        let schema = "schema S version 1 {\n  entity E \"e\" {\n    x: Z \"x\";\n  }\n}\n";
        let mut let_chain_2 = String::from("let a_0 = 2 in ");
        for k in 1..=24 {
            let_chain_2.push_str(&format!(
                "let a_{k} = a_{prev} * a_{prev} in ",
                prev = k - 1
            ));
        }
        let_chain_2.push_str("a_24 == e.x");
        let law =
            format!("law L using S {{\n  invariant required big_c(e: E) {{ {let_chain_2} }}\n}}\n");
        let map = "archmap M using S {\n  origin o0 observed via static_analysis @ \"src/a.rs:1\";\n  snapshot v1 by o0 {\n    subject e1: E { x = 1; }\n  }\n}\n";
        let ir = build_ir(schema, &law, map);
        let inv = &ir.constraint_system.invariants["L.big_c"];
        let env = PolyLowerEnv {
            ir: &ir,
            snapshot_id: Some("v1"),
            domain: CoeffDomain::Z,
            var_polys: BTreeMap::new(),
            entity_params: BTreeSet::from(["e".to_owned()]),
            field_vars: BTreeMap::from([(("e".to_owned(), "x".to_owned()), PolyExpr::state("x"))]),
            post_field_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
        };
        let err = formula_to_poly_equations(&inv.body, &env).unwrap_err();
        assert!(
            matches!(
                err,
                PolyLowerError::ResourceLimitExceeded { ref info, .. }
                    if info.limit_name == "max_bigint_bits"
            ),
            "expected max_bigint_bits, got {err:?}"
        );

        let mut let_chain_65536 = String::from("let a_0 = 65536 in ");
        for k in 1..=24 {
            let_chain_65536.push_str(&format!(
                "let a_{k} = a_{prev} * a_{prev} in ",
                prev = k - 1
            ));
        }
        let_chain_65536.push_str("a_24 == e.x");
        let law2 = format!(
            "law L using S {{\n  invariant required big_c2(e: E) {{ {let_chain_65536} }}\n}}\n"
        );
        let ir2 = build_ir(schema, &law2, map);
        let inv2 = &ir2.constraint_system.invariants["L.big_c2"];
        let env2 = PolyLowerEnv { ir: &ir2, ..env };
        let err2 = formula_to_poly_equations(&inv2.body, &env2).unwrap_err();
        assert!(
            matches!(
                err2,
                PolyLowerError::ResourceLimitExceeded { ref info, .. }
                    if info.limit_name == "max_bigint_bits"
            ),
            "expected max_bigint_bits, got {err2:?}"
        );
    }

    #[test]
    fn issue7086_diamond_view_dag_and_control_cancellation() {
        let schema = "schema S version 1 {\n  entity E \"e\" {\n    x: Z \"x\";\n  }\n}\n";
        let mut views = String::from("  view v_0(e: E): Z = e.x;\n");
        for k in 1..=25 {
            views.push_str(&format!(
                "  view v_{k}(e: E): Z = v_{prev}(e) + v_{prev}(e);\n",
                prev = k - 1
            ));
        }
        let law = format!(
            "law L using S {{\n{views}  invariant required inv(e: E) {{ v_25(e) == 0 }}\n}}\n"
        );
        let map = "archmap M using S {\n  origin o0 observed via static_analysis @ \"src/a.rs:1\";\n  snapshot v1 by o0 {\n    subject e1: E { x = 0; }\n  }\n}\n";
        let ir = build_ir(schema, &law, map);
        let inv = &ir.constraint_system.invariants["L.inv"];
        let env = PolyLowerEnv {
            ir: &ir,
            snapshot_id: Some("v1"),
            domain: CoeffDomain::Z,
            var_polys: BTreeMap::new(),
            entity_params: BTreeSet::from(["e".to_owned()]),
            field_vars: BTreeMap::from([(("e".to_owned(), "x".to_owned()), PolyExpr::state("x"))]),
            post_field_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
        };
        let eqs = formula_to_poly_equations(&inv.body, &env).unwrap();
        assert_eq!(eqs.len(), 1);
        let (row, rhs) = poly_to_affine_row(&eqs[0], &["x".to_owned()], &CoeffDomain::Z).unwrap();
        assert_eq!(row, vec![ScalarLit::int(1i64 << 25)]);
        assert_eq!(rhs, ScalarLit::int(0));

        // Control cancellation (Timeout / SIGINT / SIGTERM) must interrupt lowering immediately
        for (sig, flag) in [
            (Signal::Timeout, archsig_common::control::TIMEOUT_FLAG),
            (Signal::Int, 2),
            (Signal::Term, 15),
        ] {
            let stopped = std::sync::Arc::new(std::sync::atomic::AtomicI32::new(flag));
            let ctrl = archsig_common::control::Control::from_signal_flag(stopped, 2, 15);
            let res = archsig_shigure::control::run_with_context(&ir.limits, &ctrl, || {
                formula_to_poly_equations(&inv.body, &env)
            });
            assert!(
                matches!(res, Err(PolyLowerError::Cancelled { signal, .. }) if signal == sig),
                "expected Cancelled({sig:?}), got {res:?}"
            );
        }

        // Verify command entrypoints propagate Control cancellation with canonical exit codes (124 / 130 / 143)
        for (sig, flag, expected_exit) in [
            (Signal::Timeout, archsig_common::control::TIMEOUT_FLAG, 124),
            (Signal::Int, 2, 130),
            (Signal::Term, 15, 143),
        ] {
            let stopped = std::sync::Arc::new(std::sync::atomic::AtomicI32::new(flag));
            let ctrl = archsig_common::control::Control::from_signal_flag(stopped, 2, 15);
            let ctx = crate::shigure_bridge::CompileCtx {
                ir: &ir,
                control: &ctrl,
                state_dir: None,
                no_cache: true,
                no_fsync: true,
                source_freshness: archsig_ir::SourceFreshness::Fresh,
            };
            let req = crate::compose::ComposeRequest::Visibility {
                snapshots: vec!["v1".to_owned()],
                exposes: Vec::new(),
                change: None,
            };
            let (env_resp, _) = crate::compose::compile_and_run_compose(&ctx, &req).unwrap();
            assert_eq!(env_resp.exit_code, expected_exit, "signal={sig:?}");
        }

        // Fixed limit `max_poly_lower_steps` must map to AskHuman (not AdjustLimit)
        let action = crate::shigure_silence::build_adjust_limit_action(
            "max_poly_lower_steps",
            MAX_POLY_LOWER_STEPS as u64,
            (MAX_POLY_LOWER_STEPS + 1) as u64,
        );
        assert!(matches!(action, archsig_ir::NextAction::AskHuman { .. }));
    }
}
