//! 統一 IR 式・不変条件 → SHIGURE `PolyExpr` / `ScalarLit` / アフィン行変換器。

use archsig_ir::{FieldState, IrValue, IrView, ProvenanceRef, UnifiedIr};
use archsig_lang::ast::archmap::{OriginKind, OriginMode};
use archsig_lang::ast::expr::{BinaryOp, Expr, ExprKind, UnaryOp};
use archsig_lang::ast::types::DeclRef;
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::provenance::{OriginKind as ShOriginKind, SourceRef};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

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

/// 式集合から単一の数値係数域（`Z` / `Q` / `Fp(p)`）を推論する。
pub fn detect_coeff_domain(
    exprs: &[&Expr],
    params: &[(String, ResolvedType)],
    ir: &UnifiedIr,
) -> Result<CoeffDomain, PolyLowerError> {
    let mut has_z = false;
    let mut has_int_lit = false;
    let mut has_q = false;
    let mut fp_mods = BTreeSet::new();

    for (_, ty) in params {
        record_type_domain(ty, ir, &mut has_z, &mut has_q, &mut fp_mods);
    }
    for e in exprs {
        scan_expr_domain(e, &mut has_int_lit, &mut has_q, &mut fp_mods);
    }
    let has_eff_z = has_z || (has_int_lit && !has_q && fp_mods.is_empty());
    let ring_count = usize::from(has_eff_z) + usize::from(has_q) + fp_mods.len();
    if ring_count > 1 {
        return Err(PolyLowerError::UnsupportedCoeffDomain(
            "mixed numeric rings inside polynomial task".to_owned(),
        ));
    }
    if has_q {
        Ok(CoeffDomain::Q)
    } else if let Some(p) = fp_mods.into_iter().next() {
        Ok(CoeffDomain::Fp(p))
    } else {
        Ok(CoeffDomain::Z)
    }
}

fn record_type_domain(
    ty: &ResolvedType,
    ir: &UnifiedIr,
    has_z: &mut bool,
    has_q: &mut bool,
    fp_mods: &mut BTreeSet<num_bigint::BigUint>,
) {
    match ty {
        ResolvedType::Z => *has_z = true,
        ResolvedType::Q => *has_q = true,
        ResolvedType::Fp(p) => {
            fp_mods.insert(p.clone());
        }
        ResolvedType::Entity(q) | ResolvedType::Ref(q) | ResolvedType::Owned { target: q, .. } => {
            if let Some(ent) = ir.object_model.entities.get(q) {
                for f in &ent.fields {
                    record_type_domain(&f.ty, ir, has_z, has_q, fp_mods);
                }
            }
        }
        ResolvedType::Arrow(q) => {
            if let Some(arr) = ir.object_model.arrows.get(q) {
                for f in &arr.fields {
                    record_type_domain(&f.ty, ir, has_z, has_q, fp_mods);
                }
            }
        }
        _ => {}
    }
}

fn scan_expr_domain(
    expr: &Expr,
    has_int_lit: &mut bool,
    has_q: &mut bool,
    fp_mods: &mut BTreeSet<num_bigint::BigUint>,
) {
    match &expr.kind {
        ExprKind::Int(_) => *has_int_lit = true,
        ExprKind::Rat { .. } => *has_q = true,
        ExprKind::Fp(fp) => {
            fp_mods.insert(fp.modulus.clone());
        }
        ExprKind::Some(inner)
        | ExprKind::Annotated { expr: inner, .. }
        | ExprKind::Unary { expr: inner, .. }
        | ExprKind::Pow { base: inner, .. }
        | ExprKind::FieldAccess { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. } => {
            scan_expr_domain(inner, has_int_lit, has_q, fp_mods);
        }
        ExprKind::Binary { lhs, rhs, .. }
        | ExprKind::Let {
            value: lhs,
            body: rhs,
            ..
        } => {
            scan_expr_domain(lhs, has_int_lit, has_q, fp_mods);
            scan_expr_domain(rhs, has_int_lit, has_q, fp_mods);
        }
        ExprKind::Call { callee, args } => {
            scan_expr_domain(callee, has_int_lit, has_q, fp_mods);
            for a in args {
                scan_expr_domain(a, has_int_lit, has_q, fp_mods);
            }
        }
        ExprKind::Tuple(xs) | ExprKind::ListLit(xs) | ExprKind::SetLit(xs) => {
            for x in xs {
                scan_expr_domain(x, has_int_lit, has_q, fp_mods);
            }
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            scan_expr_domain(cond, has_int_lit, has_q, fp_mods);
            scan_expr_domain(then_branch, has_int_lit, has_q, fp_mods);
            scan_expr_domain(else_branch, has_int_lit, has_q, fp_mods);
        }
        _ => {}
    }
}

/// 論理式（等式の連言 `a == b and ...`）を `p_i = 0` 多項式残差列へ分解する。
pub fn formula_to_poly_equations(
    expr: &Expr,
    env: &PolyLowerEnv<'_>,
) -> Result<Vec<PolyExpr>, PolyLowerError> {
    match &expr.kind {
        ExprKind::Binary {
            op: BinaryOp::And,
            lhs,
            rhs,
        } => {
            let mut out = formula_to_poly_equations(lhs, env)?;
            out.extend(formula_to_poly_equations(rhs, env)?);
            Ok(out)
        }
        ExprKind::Binary {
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
    expr: &Expr,
    env: &PolyLowerEnv<'_>,
    depth: usize,
) -> Result<PolyExpr, PolyLowerError> {
    if depth >= MAX_VIEW_INLINE_DEPTH {
        return Err(PolyLowerError::NonPolynomial(
            "view expansion depth exceeded".to_owned(),
        ));
    }
    match &expr.kind {
        ExprKind::Int(n) => Ok(PolyExpr::constant(int_to_scalar(n, &env.domain)?)),
        ExprKind::Rat { num, den } => {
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
        ExprKind::Fp(fp) => {
            if env.domain != CoeffDomain::Fp(fp.modulus.clone()) {
                return Err(PolyLowerError::UnsupportedCoeffDomain(format!(
                    "Fp({}) literal mismatches {}",
                    fp.modulus, env.domain
                )));
            }
            ScalarLit::fp(fp.value.clone(), fp.modulus.clone())
                .map(PolyExpr::constant)
                .ok_or_else(|| PolyLowerError::UnsupportedCoeffDomain("invalid Fp literal".into()))
        }
        ExprKind::Var(name) => {
            if let Some(p) = env.var_polys.get(name) {
                return Ok(p.clone());
            }
            if let Some(p) = env.arg_vars.get(name) {
                return Ok(p.clone());
            }
            if let Some(v) = resolve_view(env.ir, env.module_name, name, None) {
                return inline_view_poly(v, &[], env, depth);
            }
            Err(PolyLowerError::NonPolynomial(format!(
                "unknown variable `{name}` in polynomial lowering"
            )))
        }
        ExprKind::QualDecl(dref) => {
            let Some(v) = resolve_view_declref(env.ir, env.module_name, dref) else {
                return Err(PolyLowerError::NonPolynomial(format!(
                    "unknown qualified decl `{}`",
                    dref.joined()
                )));
            };
            inline_view_poly(v, &[], env, depth)
        }
        ExprKind::FieldAccess { target, field, .. } => {
            if let ExprKind::Var(param) = &target.kind {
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
        ExprKind::Call { callee, args } => {
            let v = match &callee.kind {
                ExprKind::Var(name) => resolve_view(env.ir, env.module_name, name, None),
                ExprKind::QualDecl(dref) => resolve_view_declref(env.ir, env.module_name, dref),
                _ => None,
            }
            .ok_or_else(|| {
                PolyLowerError::NonPolynomial("non-view call in polynomial lowering".to_owned())
            })?;
            inline_view_ast_call(v, args, env, depth)
        }
        ExprKind::Annotated { expr: inner, .. } => expr_to_poly(inner, env, depth),
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Ok(PolyExpr::negate(expr_to_poly(inner, env, depth)?)),
        ExprKind::Pow { base, exp } => Ok(PolyExpr::pow(expr_to_poly(base, env, depth)?, *exp)),
        ExprKind::Binary { op, lhs, rhs } => {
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
        ExprKind::Let { name, value, body } => {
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
        Some(FieldState::Known {
            value, provenance, ..
        }) => match value {
            IrValue::Missing => Ok(PolyExpr::unobserved(
                format!("{}.{field}", subj.id),
                Some(provenance_to_source_ref(provenance)),
            )),
            IrValue::Int(n) => Ok(PolyExpr::constant(int_to_scalar(n, domain)?)),
            IrValue::Rat(r) if matches!(domain, CoeffDomain::Q) => {
                ScalarLit::rat(r.num.clone(), r.den.clone())
                    .map(PolyExpr::constant)
                    .ok_or_else(|| PolyLowerError::UnsupportedCoeffDomain("zero den".into()))
            }
            IrValue::Fp { value, modulus } if *domain == CoeffDomain::Fp(modulus.clone()) => {
                ScalarLit::fp(value.clone(), modulus.clone())
                    .map(PolyExpr::constant)
                    .ok_or_else(|| PolyLowerError::UnsupportedCoeffDomain("bad Fp".into()))
            }
            _ => Err(PolyLowerError::UnsupportedCoeffDomain(format!(
                "field `{}.{field}` type does not match {domain}",
                subj.id
            ))),
        },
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

fn inline_view_ast_call(
    v: &IrView,
    args: &[Expr],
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
        let is_entity_param = matches!(
            pty,
            ResolvedType::Entity(_)
                | ResolvedType::Ref(_)
                | ResolvedType::Owned { .. }
                | ResolvedType::Arrow(_)
        );
        if is_entity_param {
            if let ExprKind::Var(caller_name) = &arg_expr.kind {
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
    expr_to_poly(&v.raw_ast.body, &sub, depth + 1)
}

fn inline_view_poly(
    v: &IrView,
    arg_polys: &[PolyExpr],
    env: &PolyLowerEnv<'_>,
    depth: usize,
) -> Result<PolyExpr, PolyLowerError> {
    let mut sub = env.clone();
    sub.module_name = &v.module;
    if v.params.len() != arg_polys.len() {
        return Err(PolyLowerError::NonPolynomial(format!(
            "view `{}` arity mismatch",
            v.qname
        )));
    }
    for ((pname, _), ap) in v.params.iter().zip(arg_polys.iter()) {
        sub.var_polys.insert(pname.clone(), ap.clone());
    }
    expr_to_poly(&v.raw_ast.body, &sub, depth + 1)
}

fn resolve_view<'a>(
    ir: &'a UnifiedIr,
    module_name: &str,
    name: &str,
    module_opt: Option<&str>,
) -> Option<&'a IrView> {
    if let Some(m) = module_opt {
        return ir.visibility_cover.views.get(&format!("{m}.{name}"));
    }
    let local = format!("{module_name}.{name}");
    if let Some(v) = ir.visibility_cover.views.get(&local) {
        return Some(v);
    }
    ir.visibility_cover.views.values().find(|v| v.name == name)
}

fn resolve_view_declref<'a>(
    ir: &'a UnifiedIr,
    module_name: &str,
    dref: &DeclRef,
) -> Option<&'a IrView> {
    resolve_view(ir, module_name, &dref.name, dref.module.as_deref())
}

/// アフィン形式 `a_0*x_0 + ... + a_{n-1}*x_{n-1} = rhs`（`poly = 0`）を抽出する。
pub fn poly_to_affine_row(
    poly: &PolyExpr,
    var_names: &[String],
    domain: &CoeffDomain,
) -> Result<(Vec<ScalarLit>, ScalarLit), PolyLowerError> {
    let affine = eval_affine_poly(poly, var_names.len(), var_names, domain)?;
    let mut row = Vec::with_capacity(var_names.len());
    for c in &affine.coeffs {
        row.push(bigint_or_q_to_scalar(c, domain)?);
    }
    let rhs = bigint_or_q_to_scalar(&neg_coeff(&affine.constant), domain)?;
    Ok((row, rhs))
}

#[derive(Clone)]
enum AffCoeff {
    Z(BigInt),
    Q { num: BigInt, den: BigInt },
    Fp { val: BigInt, m: num_bigint::BigUint },
}

#[derive(Clone)]
struct AffForm {
    coeffs: Vec<AffCoeff>,
    constant: AffCoeff,
}

fn zero_coeff(domain: &CoeffDomain) -> AffCoeff {
    match domain {
        CoeffDomain::Z => AffCoeff::Z(BigInt::zero()),
        CoeffDomain::Q => AffCoeff::Q {
            num: BigInt::zero(),
            den: 1.into(),
        },
        CoeffDomain::Fp(m) => AffCoeff::Fp {
            val: BigInt::zero(),
            m: m.clone(),
        },
    }
}

fn add_coeff(a: &AffCoeff, b: &AffCoeff) -> AffCoeff {
    use num_integer::Integer;
    match (a, b) {
        (AffCoeff::Z(x), AffCoeff::Z(y)) => AffCoeff::Z(x + y),
        (AffCoeff::Q { num: an, den: ad }, AffCoeff::Q { num: bn, den: bd }) => {
            let n = an * bd + bn * ad;
            let d = ad * bd;
            let g = n.gcd(&d);
            AffCoeff::Q {
                num: n / &g,
                den: d / g,
            }
        }
        (AffCoeff::Fp { val: x, m }, AffCoeff::Fp { val: y, .. }) => AffCoeff::Fp {
            val: (x + y).mod_floor(&BigInt::from(m.clone())),
            m: m.clone(),
        },
        _ => a.clone(),
    }
}

fn mul_coeff(a: &AffCoeff, b: &AffCoeff) -> AffCoeff {
    use num_integer::Integer;
    match (a, b) {
        (AffCoeff::Z(x), AffCoeff::Z(y)) => AffCoeff::Z(x * y),
        (AffCoeff::Q { num: an, den: ad }, AffCoeff::Q { num: bn, den: bd }) => {
            let n = an * bn;
            let d = ad * bd;
            let g = n.gcd(&d);
            AffCoeff::Q {
                num: n / &g,
                den: d / g,
            }
        }
        (AffCoeff::Fp { val: x, m }, AffCoeff::Fp { val: y, .. }) => AffCoeff::Fp {
            val: (x * y).mod_floor(&BigInt::from(m.clone())),
            m: m.clone(),
        },
        _ => a.clone(),
    }
}

fn neg_coeff(a: &AffCoeff) -> AffCoeff {
    use num_integer::Integer;
    match a {
        AffCoeff::Z(x) => AffCoeff::Z(-x),
        AffCoeff::Q { num, den } => AffCoeff::Q {
            num: -num,
            den: den.clone(),
        },
        AffCoeff::Fp { val, m } => AffCoeff::Fp {
            val: (-val).mod_floor(&BigInt::from(m.clone())),
            m: m.clone(),
        },
    }
}

fn is_zero_coeff(a: &AffCoeff) -> bool {
    match a {
        AffCoeff::Z(x) | AffCoeff::Q { num: x, .. } | AffCoeff::Fp { val: x, .. } => x.is_zero(),
    }
}

fn scalar_to_aff(s: &ScalarLit, domain: &CoeffDomain) -> Result<AffCoeff, PolyLowerError> {
    match (s, domain) {
        (ScalarLit::Z(n), CoeffDomain::Z) => Ok(AffCoeff::Z(n.clone())),
        (ScalarLit::Q { num, den }, CoeffDomain::Q) => Ok(AffCoeff::Q {
            num: num.clone(),
            den: den.clone(),
        }),
        (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(m)) if modulus == m => {
            Ok(AffCoeff::Fp {
                val: BigInt::from(value.clone()),
                m: m.clone(),
            })
        }
        _ => Err(PolyLowerError::UnsupportedCoeffDomain(format!(
            "scalar `{s}` does not match {domain}"
        ))),
    }
}

fn bigint_or_q_to_scalar(c: &AffCoeff, domain: &CoeffDomain) -> Result<ScalarLit, PolyLowerError> {
    match (c, domain) {
        (AffCoeff::Z(n), CoeffDomain::Z) => Ok(ScalarLit::int(n.clone())),
        (AffCoeff::Q { num, den }, CoeffDomain::Q) => ScalarLit::rat(num.clone(), den.clone())
            .ok_or_else(|| PolyLowerError::UnsupportedCoeffDomain("zero den".into())),
        (AffCoeff::Fp { val, m }, CoeffDomain::Fp(exp)) if m == exp => {
            ScalarLit::fp(val.clone(), m.clone())
                .ok_or_else(|| PolyLowerError::UnsupportedCoeffDomain("bad Fp".into()))
        }
        _ => Err(PolyLowerError::UnsupportedCoeffDomain(
            "coeff mismatch".into(),
        )),
    }
}

fn eval_affine_poly(
    poly: &PolyExpr,
    nvars: usize,
    var_names: &[String],
    domain: &CoeffDomain,
) -> Result<AffForm, PolyLowerError> {
    let mut unobserved = BTreeSet::new();
    poly.collect_unobserved(&mut unobserved);
    if !unobserved.is_empty() {
        return Err(PolyLowerError::Unobserved(unobserved));
    }
    match poly {
        PolyExpr::Const(s) => Ok(AffForm {
            coeffs: vec![zero_coeff(domain); nvars],
            constant: scalar_to_aff(s, domain)?,
        }),
        PolyExpr::StateVar(v) | PolyExpr::ArgVar(v) | PolyExpr::ParamVar(v) => {
            let idx = var_names.iter().position(|n| n == v).ok_or_else(|| {
                PolyLowerError::NonPolynomial(format!("undeclared linear variable `{v}`"))
            })?;
            let mut coeffs = vec![zero_coeff(domain); nvars];
            coeffs[idx] = scalar_to_aff(&int_to_scalar(&1.into(), domain)?, domain)?;
            Ok(AffForm {
                coeffs,
                constant: zero_coeff(domain),
            })
        }
        PolyExpr::Neg(inner) => {
            let f = eval_affine_poly(inner, nvars, var_names, domain)?;
            Ok(AffForm {
                coeffs: f.coeffs.iter().map(neg_coeff).collect(),
                constant: neg_coeff(&f.constant),
            })
        }
        PolyExpr::Add(a, b) => {
            let fa = eval_affine_poly(a, nvars, var_names, domain)?;
            let fb = eval_affine_poly(b, nvars, var_names, domain)?;
            Ok(AffForm {
                coeffs: fa
                    .coeffs
                    .iter()
                    .zip(fb.coeffs.iter())
                    .map(|(x, y)| add_coeff(x, y))
                    .collect(),
                constant: add_coeff(&fa.constant, &fb.constant),
            })
        }
        PolyExpr::Sub(a, b) => {
            let fa = eval_affine_poly(a, nvars, var_names, domain)?;
            let fb = eval_affine_poly(b, nvars, var_names, domain)?;
            Ok(AffForm {
                coeffs: fa
                    .coeffs
                    .iter()
                    .zip(fb.coeffs.iter())
                    .map(|(x, y)| add_coeff(x, &neg_coeff(y)))
                    .collect(),
                constant: add_coeff(&fa.constant, &neg_coeff(&fb.constant)),
            })
        }
        PolyExpr::Mul(a, b) => {
            let fa = eval_affine_poly(a, nvars, var_names, domain)?;
            let fb = eval_affine_poly(b, nvars, var_names, domain)?;
            let a_const = fa.coeffs.iter().all(is_zero_coeff);
            let b_const = fb.coeffs.iter().all(is_zero_coeff);
            if a_const {
                Ok(AffForm {
                    coeffs: fb
                        .coeffs
                        .iter()
                        .map(|c| mul_coeff(&fa.constant, c))
                        .collect(),
                    constant: mul_coeff(&fa.constant, &fb.constant),
                })
            } else if b_const {
                Ok(AffForm {
                    coeffs: fa
                        .coeffs
                        .iter()
                        .map(|c| mul_coeff(c, &fb.constant))
                        .collect(),
                    constant: mul_coeff(&fa.constant, &fb.constant),
                })
            } else {
                Err(PolyLowerError::Nonlinear(
                    "nonlinear variable product in affine extraction".to_owned(),
                ))
            }
        }
        PolyExpr::Pow(base, exp) => {
            if *exp == 0 {
                Ok(AffForm {
                    coeffs: vec![zero_coeff(domain); nvars],
                    constant: scalar_to_aff(&int_to_scalar(&1.into(), domain)?, domain)?,
                })
            } else if *exp == 1 {
                eval_affine_poly(base, nvars, var_names, domain)
            } else {
                let fb = eval_affine_poly(base, nvars, var_names, domain)?;
                if fb.coeffs.iter().all(is_zero_coeff) {
                    let mut c = scalar_to_aff(&int_to_scalar(&1.into(), domain)?, domain)?;
                    for _ in 0..*exp {
                        c = mul_coeff(&c, &fb.constant);
                    }
                    Ok(AffForm {
                        coeffs: vec![zero_coeff(domain); nvars],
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
            let mut s = BTreeSet::new();
            s.insert(slot.clone());
            Err(PolyLowerError::Unobserved(s))
        }
    }
}
