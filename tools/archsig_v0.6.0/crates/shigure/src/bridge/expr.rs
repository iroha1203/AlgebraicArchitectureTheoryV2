//! 通常 `CheckedLaw` AST（`ExprKind`）から `PolyExpr`・等式群・線形係数への厳密な変換。

use crate::ir::result::SilenceReason;
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_common::types::Type;
use archsig_input::law::CheckedLaw;
use archsig_input::law::ast::{BinOp, ExprId, ExprKind, UnOp};
use archsig_input::law::ir::Callee;
use archsig_input::law::model::Signature;
use num_bigint::BigInt;
use num_traits::One;
use std::collections::{BTreeMap, BTreeSet};

const MAX_VIEW_INLINE_DEPTH: usize = 16;

pub(super) struct ExprLowerCtx<'a> {
    pub(super) law: &'a CheckedLaw,
    pub(super) domain: &'a CoeffDomain,
    pub(super) entity_full: &'a str,
    pub(super) root_param: &'a str,
    pub(super) scalar_coords: &'a BTreeSet<String>,
    pub(super) param_vars: &'a BTreeSet<String>,
    pub(super) local_vars: BTreeMap<String, PolyExpr>,
    pub(super) active_views: BTreeSet<String>,
    pub(super) depth: usize,
    pub(super) decl_name: &'a str,
}

impl<'a> ExprLowerCtx<'a> {
    pub(super) fn unsupported(
        &self,
        reason: impl Into<String>,
        span: (usize, usize),
    ) -> SilenceReason {
        SilenceReason::ApplicabilityConditionNotMet {
            condition: "bridge_polynomial_subset".to_owned(),
            detail: format!(
                "{} (declaration `{}` span {}..{})",
                reason.into(),
                self.decl_name,
                span.0,
                span.1
            ),
        }
    }
}

pub(super) fn type_to_coeff_domain(ty: &Type) -> Option<CoeffDomain> {
    match ty {
        Type::Z => Some(CoeffDomain::Z),
        Type::Q => Some(CoeffDomain::Q),
        Type::Fp(p) => p.parse().ok().map(CoeffDomain::Fp),
        _ => None,
    }
}

pub(super) fn unwrap_group(law: &CheckedLaw, mut expr_id: ExprId) -> ExprId {
    while let Some(node) = law.program().nodes.get(expr_id) {
        if let ExprKind::Group(inner) = node.kind {
            expr_id = inner;
        } else {
            break;
        }
    }
    expr_id
}

pub(super) fn int_scalar_lit(raw: &str, domain: &CoeffDomain) -> Result<ScalarLit, String> {
    let n = raw
        .parse::<BigInt>()
        .map_err(|e| format!("invalid integer literal `{raw}`: {e}"))?;
    match domain {
        CoeffDomain::Z => Ok(ScalarLit::Z(n)),
        CoeffDomain::Q => Ok(ScalarLit::Q {
            num: n,
            den: BigInt::one(),
        }),
        CoeffDomain::Fp(p) => {
            let Some(u) = n.to_biguint() else {
                return Err(format!("negative literal `{raw}` in Fp({p})"));
            };
            if &u >= p {
                return Err(format!("literal `{raw}` out of range for Fp({p})"));
            }
            Ok(ScalarLit::Fp {
                value: u,
                modulus: p.clone(),
            })
        }
    }
}

/// 等式または `and` 連言からなる `law` 本体を多項式等式 `lhs - rhs = 0` の列へ変換する。
/// 不等式・`or`・`=>`・量化・`if`/`match`・非多項式を含む場合は近似せず `Err(SilenceReason)` を返す。
pub(super) fn lower_law_equalities(
    ctx: &ExprLowerCtx<'_>,
    expr_id: ExprId,
) -> Result<Vec<PolyExpr>, SilenceReason> {
    let id = unwrap_group(ctx.law, expr_id);
    let Some(node) = ctx.law.program().nodes.get(id) else {
        return Err(ctx.unsupported("missing expression node in law body", (0, 0)));
    };
    match &node.kind {
        ExprKind::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            let mut out = lower_law_equalities(ctx, *lhs)?;
            out.extend(lower_law_equalities(ctx, *rhs)?);
            Ok(out)
        }
        ExprKind::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            let l = lower_poly_ast(ctx, *lhs)?;
            let r = lower_poly_ast(ctx, *rhs)?;
            Ok(vec![PolyExpr::diff(l, r)])
        }
        _ => Err(ctx.unsupported(
            "law body outside conjunction of polynomial equalities `=` (inequalities, implications, quantifiers, and branching are not approximated)",
            node.span,
        )),
    }
}

/// スカラー AST 式を `PolyExpr` へ変換する（対象外は一切近似せず `SilenceReason` を返す）。
pub(super) fn lower_poly_ast(
    ctx: &ExprLowerCtx<'_>,
    expr_id: ExprId,
) -> Result<PolyExpr, SilenceReason> {
    let id = unwrap_group(ctx.law, expr_id);
    let Some(node) = ctx.law.program().nodes.get(id) else {
        return Err(ctx.unsupported("missing expression node", (0, 0)));
    };
    match &node.kind {
        ExprKind::Int(raw) => int_scalar_lit(raw, ctx.domain)
            .map(PolyExpr::Const)
            .map_err(|msg| ctx.unsupported(msg, node.span)),
        ExprKind::Unary {
            op: UnOp::Neg,
            operand,
        } => Ok(PolyExpr::negate(lower_poly_ast(ctx, *operand)?)),
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinOp::Add => Ok(PolyExpr::sum(
                lower_poly_ast(ctx, *lhs)?,
                lower_poly_ast(ctx, *rhs)?,
            )),
            BinOp::Sub => Ok(PolyExpr::diff(
                lower_poly_ast(ctx, *lhs)?,
                lower_poly_ast(ctx, *rhs)?,
            )),
            BinOp::Mul => Ok(PolyExpr::prod(
                lower_poly_ast(ctx, *lhs)?,
                lower_poly_ast(ctx, *rhs)?,
            )),
            other => Err(ctx.unsupported(
                format!("unsupported binary operator `{other:?}` in polynomial expression"),
                node.span,
            )),
        },
        ExprKind::Dotted(parts) => match parts.as_slice() {
            [single] => {
                let name = single.name.as_str();
                if let Some(bound) = ctx.local_vars.get(name) {
                    Ok(bound.clone())
                } else if ctx.param_vars.contains(name) {
                    Ok(PolyExpr::ParamVar(name.to_owned()))
                } else {
                    Err(ctx.unsupported(
                        format!("identifier `{name}` is not a scalar parameter or local binding"),
                        node.span,
                    ))
                }
            }
            [base, field] if base.name == ctx.root_param => {
                resolve_entity_scalar_field(ctx, &field.name, node.ty.as_ref(), node.span)
            }
            _ => Err(ctx.unsupported(
                "multi-hop or non-root projection is outside the single-entity polynomial bridge subset",
                node.span,
            )),
        },
        ExprKind::Field { base, name } => {
            let base_id = unwrap_group(ctx.law, *base);
            let is_root = matches!(
                ctx.law.program().nodes.get(base_id).map(|n| &n.kind),
                Some(ExprKind::Dotted(parts)) if parts.len() == 1 && parts[0].name == ctx.root_param
            );
            if !is_root {
                return Err(ctx.unsupported(
                    "field projection on nested value is outside polynomial bridge subset",
                    node.span,
                ));
            }
            resolve_entity_scalar_field(ctx, &name.name, node.ty.as_ref(), node.span)
        }
        ExprKind::Let { name, value, body } => {
            if ctx.scalar_coords.contains(&name.name) || ctx.param_vars.contains(&name.name) {
                return Err(ctx.unsupported(
                    format!("let-binding `{}` shadows coordinate or parameter", name.name),
                    node.span,
                ));
            }
            let val_expr = lower_poly_ast(ctx, *value)?;
            let mut next_locals = ctx.local_vars.clone();
            next_locals.insert(name.name.clone(), val_expr);
            let sub = ExprLowerCtx {
                law: ctx.law,
                domain: ctx.domain,
                entity_full: ctx.entity_full,
                root_param: ctx.root_param,
                scalar_coords: ctx.scalar_coords,
                param_vars: ctx.param_vars,
                local_vars: next_locals,
                active_views: ctx.active_views.clone(),
                depth: ctx.depth,
                decl_name: ctx.decl_name,
            };
            lower_poly_ast(&sub, *body)
        }
        ExprKind::Call { callee, args } => {
            if let Some(Callee::Builtin("rat")) = ctx.law.program().callees.get(callee) {
                return lower_rat_builtin(ctx, args, node.span);
            }
            if ctx.depth >= MAX_VIEW_INLINE_DEPTH {
                return Err(ctx.unsupported(
                    "view call expansion depth limit exceeded in polynomial bridge",
                    node.span,
                ));
            }
            let Some(Callee::View(view_name)) = ctx.law.program().callees.get(callee) else {
                return Err(ctx.unsupported(
                    "non-view function or constructor call is outside polynomial bridge subset",
                    node.span,
                ));
            };
            if !ctx.active_views.insert_or_check(view_name) {
                return Err(ctx.unsupported(
                    format!("recursive view call `{view_name}` is outside polynomial bridge subset"),
                    node.span,
                ));
            }
            let Some(decl) = ctx.law.declarations().get(view_name) else {
                return Err(ctx.unsupported(
                    format!("missing declaration for called view `{view_name}`"),
                    node.span,
                ));
            };
            let Signature::View {
                params,
                returns,
                body,
            } = &decl.signature
            else {
                return Err(ctx.unsupported(
                    format!("called target `{view_name}` is not a view"),
                    node.span,
                ));
            };
            if type_to_coeff_domain(returns).as_ref() != Some(ctx.domain) {
                return Err(ctx.unsupported(
                    format!("called view `{view_name}` return type does not match domain `{}`", ctx.domain),
                    node.span,
                ));
            }
            if params.len() != args.len() {
                return Err(ctx.unsupported("view arity mismatch", node.span));
            }
            let mut sub_root: Option<&str> = None;
            let mut sub_locals = BTreeMap::new();
            for (p, &arg_id) in params.iter().zip(args) {
                if p.ty == Type::Ref(ctx.entity_full.into()) {
                    let uid = unwrap_group(ctx.law, arg_id);
                    let is_same_root = matches!(
                        ctx.law.program().nodes.get(uid).map(|n| &n.kind),
                        Some(ExprKind::Dotted(parts)) if parts.len() == 1 && parts[0].name == ctx.root_param
                    );
                    if !is_same_root || sub_root.is_some() {
                        return Err(ctx.unsupported(
                            format!("entity argument to `{view_name}` must be `{}`", ctx.root_param),
                            node.span,
                        ));
                    }
                    sub_root = Some(p.name.as_str());
                } else if type_to_coeff_domain(&p.ty).as_ref() == Some(ctx.domain) {
                    sub_locals.insert(p.name.clone(), lower_poly_ast(ctx, arg_id)?);
                } else {
                    return Err(ctx.unsupported(
                        format!("view `{view_name}` parameter `{}` type is outside scalar domain", p.name),
                        node.span,
                    ));
                }
            }
            let mut next_active = ctx.active_views.clone();
            next_active.insert(view_name.clone());
            let sub = ExprLowerCtx {
                law: ctx.law,
                domain: ctx.domain,
                entity_full: ctx.entity_full,
                root_param: sub_root.unwrap_or(""),
                scalar_coords: ctx.scalar_coords,
                param_vars: ctx.param_vars,
                local_vars: sub_locals,
                active_views: next_active,
                depth: ctx.depth + 1,
                decl_name: view_name,
            };
            lower_poly_ast(&sub, *body)
        }
        other => Err(ctx.unsupported(
            format!("syntax {:?} is outside the polynomial AST subset", std::mem::discriminant(other)),
            node.span,
        )),
    }
}

trait InsertCheck {
    fn insert_or_check(&self, k: &str) -> bool;
}
impl InsertCheck for BTreeSet<String> {
    fn insert_or_check(&self, k: &str) -> bool {
        !self.contains(k)
    }
}

fn lower_rat_builtin(
    ctx: &ExprLowerCtx<'_>,
    args: &[ExprId],
    span: (usize, usize),
) -> Result<PolyExpr, SilenceReason> {
    if *ctx.domain != CoeffDomain::Q {
        return Err(ctx.unsupported(
            format!("rat(n, d) constant requires Q domain, got `{}`", ctx.domain),
            span,
        ));
    }
    let [num_id, den_id] = args else {
        return Err(ctx.unsupported("rat(n, d) requires exactly 2 arguments", span));
    };
    let num = extract_int_literal(ctx, *num_id, span)?;
    let den = extract_int_literal(ctx, *den_id, span)?;
    if den <= BigInt::from(0) {
        return Err(ctx.unsupported("rat(n, d) requires a positive denominator", span));
    }
    let lit = ScalarLit::rat(num, den)
        .ok_or_else(|| ctx.unsupported("invalid rational literal in rat(n, d)", span))?;
    Ok(PolyExpr::Const(lit))
}

fn extract_int_literal(
    ctx: &ExprLowerCtx<'_>,
    expr_id: ExprId,
    span: (usize, usize),
) -> Result<BigInt, SilenceReason> {
    let id = unwrap_group(ctx.law, expr_id);
    let Some(node) = ctx.law.program().nodes.get(id) else {
        return Err(ctx.unsupported("missing integer literal in rat(n, d)", span));
    };
    match &node.kind {
        ExprKind::Int(raw) => raw.parse::<BigInt>().map_err(|e| {
            ctx.unsupported(format!("invalid integer literal `{raw}`: {e}"), node.span)
        }),
        _ => Err(ctx.unsupported(
            "rat(n, d) arguments must be integer literals in polynomial bridge",
            node.span,
        )),
    }
}

fn resolve_entity_scalar_field(
    ctx: &ExprLowerCtx<'_>,
    field_name: &str,
    ty: Option<&Type>,
    span: (usize, usize),
) -> Result<PolyExpr, SilenceReason> {
    if ty.and_then(type_to_coeff_domain).as_ref() != Some(ctx.domain) {
        return Err(ctx.unsupported(
            format!(
                "field `{field_name}` type does not match bridge domain `{}`",
                ctx.domain
            ),
            span,
        ));
    }
    if !ctx.scalar_coords.contains(field_name) {
        return Err(ctx.unsupported(
            format!("field `{field_name}` is not registered in scalar coordinates"),
            span,
        ));
    }
    Ok(PolyExpr::StateVar(field_name.to_owned()))
}
