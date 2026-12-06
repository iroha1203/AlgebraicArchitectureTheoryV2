//! Stage B-4 `plan-obs --from-trace` 補助：行列演算・Law モジュール最小実現構築・Span 非依存引数キー。

use crate::poly_lower::{PolyLowerEnv, expr_to_poly, int_to_scalar, poly_to_affine_row};
use crate::shigure_bridge::CompileCtx;
use archsig_ir::UndeterminedCode;
use archsig_ir::model::FieldState;
use archsig_lang::ast::archmap::{ValueExpr, ValueExprKind};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::hankel::{HankelRealizationBodySpec, HankelSortSpec};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

/// Span を除外した [`ValueExpr`] の正規化キーを返す（トレースステップ引数の同値比較用）。
pub(crate) fn value_expr_canonical_key(ve: &ValueExpr) -> String {
    match &ve.kind {
        ValueExprKind::Missing => "missing".to_owned(),
        ValueExprKind::Unit => "unit".to_owned(),
        ValueExprKind::Bool(b) => format!("bool:{b}"),
        ValueExprKind::String(s) => format!("str:{s:?}"),
        ValueExprKind::Int(n) => format!("int:{n}"),
        ValueExprKind::Rat { num, den } => format!("rat:{num}/{den}"),
        ValueExprKind::Fp(fp) => format!("fp:{}:{}", fp.value, fp.modulus),
        ValueExprKind::SnapRef { snapshot, subject } => format!("snap:{snapshot}.{subject}"),
        ValueExprKind::Ident(id) => format!("ident:{id}"),
        ValueExprKind::None => "none".to_owned(),
        ValueExprKind::Some(inner) => format!("some({})", value_expr_canonical_key(inner)),
        ValueExprKind::Annotated { expr, .. } => value_expr_canonical_key(expr),
        ValueExprKind::Tuple(items) => {
            let inner: Vec<String> = items.iter().map(value_expr_canonical_key).collect();
            format!("tuple({})", inner.join(","))
        }
        ValueExprKind::List(items) => {
            let inner: Vec<String> = items.iter().map(value_expr_canonical_key).collect();
            format!("list[{}]", inner.join(","))
        }
        ValueExprKind::Set(items) => {
            let inner: Vec<String> = items.iter().map(value_expr_canonical_key).collect();
            format!("set{{{}}}", inner.join(","))
        }
        ValueExprKind::Map(pairs) => {
            let inner: Vec<String> = pairs
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{}=>{}",
                        value_expr_canonical_key(k),
                        value_expr_canonical_key(v)
                    )
                })
                .collect();
            format!("map{{{}}}", inner.join(","))
        }
        ValueExprKind::Ctor { path, args } => {
            let inner: Vec<String> = args.iter().map(value_expr_canonical_key).collect();
            format!("ctor:{}({})", path.joined(), inner.join(","))
        }
        ValueExprKind::Fn { params, .. } => format!("fn({})", params.len()),
    }
}

pub(crate) fn eval_body_path(
    body: &HankelRealizationBodySpec,
    sort: &str,
    fwd_ops: &[String],
    domain: &CoeffDomain,
) -> Option<Vec<ScalarLit>> {
    let inp = body.inputs.get(sort)?;
    let out_m = body.outputs.get(sort)?;
    let mut vec: Vec<ScalarLit> = inp.iter().filter_map(|r| r.first().cloned()).collect();
    for op_name in fwd_ops {
        let a = body.op_matrices.get(op_name)?;
        vec = mat_vec_mul(a, &vec, domain)?;
    }
    mat_vec_mul(out_m, &vec, domain)
}

pub(crate) fn mat_vec_mul(
    mat: &[Vec<ScalarLit>],
    vec: &[ScalarLit],
    domain: &CoeffDomain,
) -> Option<Vec<ScalarLit>> {
    let zero = int_to_scalar(&BigInt::zero(), domain).ok()?;
    let mut res = Vec::with_capacity(mat.len());
    for row in mat {
        if row.len() != vec.len() {
            return None;
        }
        let mut acc = zero.clone();
        for (a, x) in row.iter().zip(vec) {
            let prod = scalar_mul(a, x, domain)?;
            acc = scalar_add(&acc, &prod, domain)?;
        }
        res.push(acc);
    }
    Some(res)
}

fn scalar_add(a: &ScalarLit, b: &ScalarLit, domain: &CoeffDomain) -> Option<ScalarLit> {
    match (domain, a, b) {
        (CoeffDomain::Z, ScalarLit::Z(x), ScalarLit::Z(y)) => Some(ScalarLit::Z(x + y)),
        (CoeffDomain::Q, ScalarLit::Q { num: n1, den: d1 }, ScalarLit::Q { num: n2, den: d2 }) => {
            ScalarLit::rat(n1 * d2 + n2 * d1, d1 * d2)
        }
        (CoeffDomain::Fp(p), ScalarLit::Fp { value: v1, .. }, ScalarLit::Fp { value: v2, .. }) => {
            let m = BigInt::from(p.clone());
            ScalarLit::fp(
                (BigInt::from(v1.clone()) + BigInt::from(v2.clone())).mod_floor(&m),
                p.clone(),
            )
        }
        _ => None,
    }
}

fn scalar_mul(a: &ScalarLit, b: &ScalarLit, domain: &CoeffDomain) -> Option<ScalarLit> {
    match (domain, a, b) {
        (CoeffDomain::Z, ScalarLit::Z(x), ScalarLit::Z(y)) => Some(ScalarLit::Z(x * y)),
        (CoeffDomain::Q, ScalarLit::Q { num: n1, den: d1 }, ScalarLit::Q { num: n2, den: d2 }) => {
            ScalarLit::rat(n1 * n2, d1 * d2)
        }
        (CoeffDomain::Fp(p), ScalarLit::Fp { value: v1, .. }, ScalarLit::Fp { value: v2, .. }) => {
            let m = BigInt::from(p.clone());
            ScalarLit::fp(
                (BigInt::from(v1.clone()) * BigInt::from(v2.clone())).mod_floor(&m),
                p.clone(),
            )
        }
        _ => None,
    }
}

pub(crate) fn build_law_module_realization(
    ctx: &CompileCtx<'_>,
    mod_ops: &[&archsig_ir::model::IrOperation],
    sort_spec: &HankelSortSpec,
    domain: &CoeffDomain,
) -> Result<HankelRealizationBodySpec, (UndeterminedCode, String)> {
    for op in mod_ops {
        if op.is_guarded {
            return Err((
                UndeterminedCode::GuardedOperationRequiresModelCheck,
                format!(
                    "operation `{}` in Law module is guarded and requires bounded model checking",
                    op.qname
                ),
            ));
        }
    }

    let ent_qname = &sort_spec.name;
    let entity = ctx
        .ir
        .object_model
        .entities
        .get(ent_qname)
        .or_else(|| {
            ctx.ir
                .object_model
                .entities
                .iter()
                .find(|(k, _)| k.ends_with(&format!(".{ent_qname}")))
                .map(|(_, v)| v)
        })
        .ok_or_else(|| {
            (
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!("entity `{ent_qname}` not found for Law module comparison"),
            )
        })?;

    let state_fields: Vec<String> = entity
        .fields
        .iter()
        .filter(|f| {
            matches!(
                f.ty,
                ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_)
            )
        })
        .map(|f| f.name.clone())
        .collect();
    if state_fields.is_empty() || state_fields.len() != sort_spec.state_dim {
        return Err((
            UndeterminedCode::ApplicabilityConditionNotMet,
            format!(
                "Law module state fields count ({}) must match state_dim ({})",
                state_fields.len(),
                sort_spec.state_dim
            ),
        ));
    }

    let zero = int_to_scalar(&BigInt::zero(), domain)
        .map_err(|e| (UndeterminedCode::UnsupportedCoeffRing, e.message()))?;
    let one = int_to_scalar(&BigInt::from(1), domain)
        .map_err(|e| (UndeterminedCode::UnsupportedCoeffRing, e.message()))?;

    let n = state_fields.len();
    let snap_ref = req_snapshot_initial_state(ctx, ent_qname, &state_fields, domain);
    let b_vec = snap_ref.unwrap_or_else(|| {
        let mut v = vec![zero.clone(); n];
        if !v.is_empty() {
            v[0] = one.clone();
        }
        v
    });
    let inputs_m: Vec<Vec<ScalarLit>> = b_vec.into_iter().map(|v| vec![v]).collect();

    let mut outputs_m = vec![vec![zero.clone(); n]; sort_spec.output_dim];
    for (r_idx, row) in outputs_m.iter_mut().enumerate() {
        if r_idx < n {
            row[r_idx] = one.clone();
        }
    }

    let mut op_matrices = BTreeMap::new();
    for op in mod_ops {
        if op.raw_ast.params.is_empty() {
            continue;
        }
        let ent_param = &op.raw_ast.params[0].name;
        let mut field_vars = BTreeMap::new();
        for f in &state_fields {
            field_vars.insert(
                (ent_param.clone(), f.clone()),
                PolyExpr::StateVar(f.clone()),
            );
        }
        let mut ep = BTreeSet::new();
        ep.insert(ent_param.clone());
        let env = PolyLowerEnv {
            ir: ctx.ir,
            snapshot_id: None,
            module_name: &op.module,
            domain: domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params: ep,
            field_vars,
            post_field_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
        };

        let mut rows = vec![vec![zero.clone(); n]; n];
        for (i, row) in rows.iter_mut().enumerate() {
            row[i] = one.clone();
        }
        for pa in &op.raw_ast.post_assigns {
            let Some(pos) = state_fields.iter().position(|f| f == &pa.field) else {
                continue;
            };
            let poly = expr_to_poly(&pa.value, &env, 0).map_err(|e| {
                (
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    format!(
                        "non-polynomial op `{}` post-assign: {}",
                        op.qname,
                        e.message()
                    ),
                )
            })?;
            let (coeffs, const_neg) =
                poly_to_affine_row(&poly, &state_fields, domain).map_err(|e| {
                    (
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        format!("non-linear op `{}` post-assign: {}", op.qname, e.message()),
                    )
                })?;
            if const_neg != zero {
                return Err((
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    format!(
                        "affine constant offset in `{}` requires homogeneous linear operator for Hankel comparison",
                        op.qname
                    ),
                ));
            }
            rows[pos] = coeffs;
        }
        op_matrices.insert(op.name.clone(), rows);
    }

    Ok(HankelRealizationBodySpec {
        inputs: BTreeMap::from([(ent_qname.clone(), inputs_m)]),
        outputs: BTreeMap::from([(ent_qname.clone(), outputs_m)]),
        op_matrices,
    })
}

fn req_snapshot_initial_state(
    ctx: &CompileCtx<'_>,
    ent_qname: &str,
    fields: &[String],
    domain: &CoeffDomain,
) -> Option<Vec<ScalarLit>> {
    let snap = ctx.ir.object_model.snapshots.values().next()?;
    let subj = snap
        .subjects
        .values()
        .find(|s| s.type_qname == ent_qname || s.type_qname.ends_with(&format!(".{ent_qname}")))?;
    let mut out = Vec::with_capacity(fields.len());
    for f in fields {
        let FieldState::Known { value, ty, .. } = subj.fields.get(f)? else {
            return None;
        };
        let lit = crate::poly_lower::scalar_from_typed_ir_value(value, ty, domain)?;
        out.push(lit);
    }
    Some(out)
}
