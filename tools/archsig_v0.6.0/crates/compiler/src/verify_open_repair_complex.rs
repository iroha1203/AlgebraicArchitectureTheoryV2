//! `verify` パス 4（`open_repair`）用の変数共有＋線形係数保存 2 セル複体ビルダー。

use crate::poly_lower::{
    PolyLowerEnv, formula_to_poly_equations, poly_to_affine_row, scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{CompileCtx, eval_err_to_ir};
use archsig_common::control::Checkpoint;
use archsig_eval::{EvalCtx, EvalError, EvalTrace, EvalVal, SlotKey, eval_expr};
use archsig_ir::{FieldState, IrChange, IrInvariant, IrResult, IrValue, IrView, UnifiedIr};
use archsig_lang::ast::expr::{Expr, ExprKind, QuantDomain};
use archsig_lang::ast::types::TypeExprKind;
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::open_repair::{
    ClosedImpossibilitySpec, OpenRepairEdgeRole, OpenRepairEdgeSpec, OpenRepairFaceSpec,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) enum ComplexBuildOutcome {
    Ready(ClosedImpossibilitySpec),
    EmptyFiber,
    Unobserved(BTreeSet<SlotKey>),
    Inapplicable(String),
    Interrupted(archsig_common::control::Signal, String),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum FieldScalar {
    Q { num: BigInt, den: BigInt },
    Fp { val: BigInt, m: BigUint },
}

impl FieldScalar {
    fn from_lit(lit: &ScalarLit, domain: &CoeffDomain) -> Result<Self, String> {
        match (lit, domain) {
            (ScalarLit::Q { num, den }, CoeffDomain::Q) => {
                Ok(Self::q_reduced(num.clone(), den.clone()))
            }
            (ScalarLit::Z(n), CoeffDomain::Q) => Ok(Self::Q {
                num: n.clone(),
                den: BigInt::from(1),
            }),
            (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) if modulus == p => {
                let m_int = BigInt::from(p.clone());
                Ok(Self::Fp {
                    val: BigInt::from(value.clone()).mod_floor(&m_int),
                    m: p.clone(),
                })
            }
            _ => Err(format!("scalar {lit:?} incompatible with {domain}")),
        }
    }

    fn zero(domain: &CoeffDomain) -> Self {
        match domain {
            CoeffDomain::Fp(p) => Self::Fp {
                val: BigInt::zero(),
                m: p.clone(),
            },
            CoeffDomain::Q | CoeffDomain::Z => Self::Q {
                num: BigInt::zero(),
                den: BigInt::from(1),
            },
        }
    }

    fn q_reduced(mut n: BigInt, mut d: BigInt) -> Self {
        if d.is_zero() {
            return Self::Q {
                num: BigInt::zero(),
                den: BigInt::from(1),
            };
        }
        if d < BigInt::zero() {
            n = -n;
            d = -d;
        }
        if n.is_zero() {
            return Self::Q {
                num: BigInt::zero(),
                den: BigInt::from(1),
            };
        }
        let g = n.gcd(&d);
        Self::Q {
            num: n / &g,
            den: d / g,
        }
    }

    fn is_zero(&self) -> bool {
        match self {
            Self::Q { num, .. } => num.is_zero(),
            Self::Fp { val, .. } => val.is_zero(),
        }
    }

    fn add(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Q { num: an, den: ad }, Self::Q { num: bn, den: bd }) => {
                Self::q_reduced(an * bd + bn * ad, ad * bd)
            }
            (Self::Fp { val: a, m: ma }, Self::Fp { val: b, m: mb }) if ma == mb => Self::Fp {
                val: (a + b).mod_floor(&BigInt::from(ma.clone())),
                m: ma.clone(),
            },
            _ => self.clone(),
        }
    }

    fn sub(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Q { num: an, den: ad }, Self::Q { num: bn, den: bd }) => {
                Self::q_reduced(an * bd - bn * ad, ad * bd)
            }
            (Self::Fp { val: a, m: ma }, Self::Fp { val: b, m: mb }) if ma == mb => Self::Fp {
                val: (a - b).mod_floor(&BigInt::from(ma.clone())),
                m: ma.clone(),
            },
            _ => self.clone(),
        }
    }

    fn mul(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Q { num: an, den: ad }, Self::Q { num: bn, den: bd }) => {
                Self::q_reduced(an * bn, ad * bd)
            }
            (Self::Fp { val: a, m: ma }, Self::Fp { val: b, m: mb }) if ma == mb => Self::Fp {
                val: (a * b).mod_floor(&BigInt::from(ma.clone())),
                m: ma.clone(),
            },
            _ => self.clone(),
        }
    }

    fn div(&self, other: &Self) -> Result<Self, String> {
        if other.is_zero() {
            return Err("division by zero in transport".to_owned());
        }
        match (self, other) {
            (Self::Q { num: an, den: ad }, Self::Q { num: bn, den: bd }) => {
                Ok(Self::q_reduced(an * bd, ad * bn))
            }
            (Self::Fp { val: a, m: ma }, Self::Fp { val: b, m: mb }) if ma == mb => {
                let m_int = BigInt::from(ma.clone());
                let eg = b.extended_gcd(&m_int);
                if eg.gcd != BigInt::from(1) {
                    return Err("non-invertible modulus element in Fp".to_owned());
                }
                let inv = eg.x.mod_floor(&m_int);
                Ok(Self::Fp {
                    val: (a * inv).mod_floor(&m_int),
                    m: ma.clone(),
                })
            }
            _ => Err("mismatched field scalar rings".to_owned()),
        }
    }

    fn to_lit(&self) -> Result<ScalarLit, String> {
        match self {
            Self::Q { num, den } => {
                ScalarLit::rat(num.clone(), den.clone()).ok_or_else(|| "bad rat".to_owned())
            }
            Self::Fp { val, m } => {
                ScalarLit::fp(val.clone(), m.clone()).ok_or_else(|| "bad fp".to_owned())
            }
        }
    }
}

struct ComplexBuilder {
    base_vertex: String,
    edges: Vec<OpenRepairEdgeSpec>,
    var_edges: BTreeMap<(String, String), String>,
    scale_edges: BTreeMap<FieldScalar, String>,
}

impl ComplexBuilder {
    fn new() -> Self {
        let base_vertex = "__closed_base".to_owned();
        let e_id = OpenRepairEdgeSpec {
            name: "e_id".to_owned(),
            src: base_vertex.clone(),
            dst: base_vertex.clone(),
            role: OpenRepairEdgeRole::Fixed,
            allowed_local: Some(false),
            allowed_ambient: Some(false),
            transport: None,
        };
        Self {
            base_vertex,
            edges: vec![e_id],
            var_edges: BTreeMap::new(),
            scale_edges: BTreeMap::new(),
        }
    }

    fn ensure_var_edge(&mut self, sid: &str, fname: &str, allowed: bool) -> String {
        let key = (sid.to_owned(), fname.to_owned());
        if let Some(en) = self.var_edges.get(&key) {
            return en.clone();
        }
        let ename = format!("e_v_{}", self.var_edges.len());
        let role = if allowed {
            OpenRepairEdgeRole::AlwaysAllowed
        } else {
            OpenRepairEdgeRole::Fixed
        };
        self.edges.push(OpenRepairEdgeSpec {
            name: ename.clone(),
            src: self.base_vertex.clone(),
            dst: self.base_vertex.clone(),
            role,
            allowed_local: Some(allowed),
            allowed_ambient: Some(allowed),
            transport: None,
        });
        self.var_edges.insert(key, ename.clone());
        ename
    }

    fn ensure_scale_edge(&mut self, c: &FieldScalar) -> Result<String, String> {
        if let Some(en) = self.scale_edges.get(c) {
            return Ok(en.clone());
        }
        let lit = c.to_lit()?;
        let ename = format!("e_s_{}", self.scale_edges.len());
        self.edges.push(OpenRepairEdgeSpec {
            name: ename.clone(),
            src: self.base_vertex.clone(),
            dst: self.base_vertex.clone(),
            role: OpenRepairEdgeRole::Fixed,
            allowed_local: Some(false),
            allowed_ambient: Some(false),
            transport: Some(vec![vec![lit]]),
        });
        self.scale_edges.insert(c.clone(), ename.clone());
        Ok(ename)
    }
}

pub(crate) fn build_closed_complex(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    invs: &[&IrInvariant],
    domain: &CoeffDomain,
) -> IrResult<ComplexBuildOutcome> {
    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let allow_fields: BTreeSet<(String, String)> =
        ch.allows.iter().map(|a| a.type_field.clone()).collect();
    let mut cb = ComplexBuilder::new();
    let mut faces = Vec::new();
    let mut face_counter = 0usize;

    for inv in invs {
        // `when g` が変更可能フィールド（`allow \ fix`）に依存する場合、無ガード多項式を要する
        // 代数バックエンドの適用条件違反（`law.md §2.5.3`）として `ApplicabilityConditionNotMet` を返す。
        if let Some(w) = &inv.raw_ast.when_expr {
            let mut param_entities = BTreeMap::new();
            for (pn, pt) in &inv.entity_params {
                if let Some(tq) = type_qname(pt) {
                    param_entities.insert(pn.clone(), tq.to_owned());
                }
            }
            let mut when_fields = BTreeSet::new();
            collect_expr_field_refs(w, ctx.ir, &inv.module, &param_entities, &mut when_fields, 0);
            if when_fields
                .iter()
                .any(|tf| allow_fields.contains(tf) && !ch.fixed_fields.contains(tf))
            {
                return Ok(ComplexBuildOutcome::Inapplicable(format!(
                    "guarded invariant `{}` references mutable field(s) in `when` clause; requires bounded model checking",
                    inv.qname
                )));
            }
        }

        let subjects: Vec<Option<(&str, &str, &archsig_ir::IrSubject)>> =
            if let Some((pn, pt)) = inv.entity_params.first() {
                let Some(tq) = type_qname(pt) else {
                    return Ok(ComplexBuildOutcome::Inapplicable(format!(
                        "invariant `{}` has non-entity parameter",
                        inv.qname
                    )));
                };
                snap.subjects
                    .iter()
                    .filter(|(_, s)| s.type_qname == tq)
                    .map(|(sid, s)| Some((pn.as_str(), sid.as_str(), s)))
                    .collect()
            } else {
                vec![None]
            };
        if subjects.len() > ctx.ir.limits.max_enum_points {
            return Ok(ComplexBuildOutcome::Inapplicable(format!(
                "subject count {} exceeds max_enum_points={}",
                subjects.len(),
                ctx.ir.limits.max_enum_points
            )));
        }

        for subj_opt in subjects {
            if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
                return Ok(ComplexBuildOutcome::Interrupted(
                    sig,
                    format!("open_repair interrupted at `{}`", inv.qname),
                ));
            }

            if let Some(w) = &inv.raw_ast.when_expr {
                let ectx = EvalCtx {
                    ir: ctx.ir,
                    snapshot_id: snap_id,
                    overlay: None,
                    post_overlay: None,
                    module_name: &inv.module,
                    using_schemas: &snap.using_schemas,
                    control: Some(ctx.control),
                    excluded_subjects: None,
                };
                let mut env_eval = BTreeMap::new();
                if let Some((pn, sid, _)) = subj_opt {
                    env_eval.insert(
                        pn.to_owned(),
                        EvalVal::Known(IrValue::SubjectRef {
                            snapshot: snap_id.to_owned(),
                            subject: sid.to_owned(),
                        }),
                    );
                }
                let mut trace = EvalTrace::default();
                let when_res = match eval_expr(&ectx, w, &env_eval, &mut trace, 0) {
                    Ok(v) => v,
                    Err(EvalError::Interrupted { signal, detail }) => {
                        return Ok(ComplexBuildOutcome::Interrupted(signal, detail));
                    }
                    Err(e) => return Err(eval_err_to_ir(e)),
                };
                match when_res {
                    EvalVal::Known(IrValue::Bool(false)) => continue,
                    EvalVal::Unknown { missing_slots } => {
                        return Ok(ComplexBuildOutcome::Unobserved(missing_slots));
                    }
                    _ => {}
                }
            }

            if matches!(domain, CoeffDomain::Z) {
                face_counter += 1;
                faces.push(OpenRepairFaceSpec {
                    name: format!("face_z_{face_counter}_{}", inv.name),
                    lhs_path: vec!["e_id".to_owned()],
                    rhs_path: vec!["e_id".to_owned()],
                    fixed: false,
                    defect: vec![ScalarLit::int(1)],
                });
                continue;
            }

            let mut bend = ComplexEqCtx {
                ctx,
                snap_id,
                inv,
                domain,
                allow_fields: &allow_fields,
                ch,
                cb: &mut cb,
                faces: &mut faces,
                face_counter: &mut face_counter,
            };
            match append_subject_equation_faces(&mut bend, subj_opt) {
                Ok(()) => {}
                Err(DefectErr::Unobserved(ms)) => return Ok(ComplexBuildOutcome::Unobserved(ms)),
                Err(DefectErr::Inapplicable(reason)) => {
                    return Ok(ComplexBuildOutcome::Inapplicable(reason));
                }
            }
        }
    }

    if faces.is_empty() {
        return Ok(ComplexBuildOutcome::EmptyFiber);
    }

    Ok(ComplexBuildOutcome::Ready(ClosedImpossibilitySpec {
        kernel_dim: 1,
        vertices: vec![cb.base_vertex.clone()],
        fixed_vertices: vec![cb.base_vertex],
        permission_inclusion: true,
        edges: cb.edges,
        faces,
        ambient_extension: None,
    }))
}

enum DefectErr {
    Unobserved(BTreeSet<SlotKey>),
    Inapplicable(String),
}

struct ComplexEqCtx<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    inv: &'a IrInvariant,
    domain: &'a CoeffDomain,
    allow_fields: &'a BTreeSet<(String, String)>,
    ch: &'a IrChange,
    cb: &'a mut ComplexBuilder,
    faces: &'a mut Vec<OpenRepairFaceSpec>,
    face_counter: &'a mut usize,
}

fn is_matching_scalar_ty(ty: &ResolvedType, domain: &CoeffDomain) -> bool {
    match (ty, domain) {
        (ResolvedType::Z, CoeffDomain::Z) | (ResolvedType::Q, CoeffDomain::Q) => true,
        (ResolvedType::Fp(p1), CoeffDomain::Fp(p2)) => p1 == p2,
        _ => false,
    }
}

fn type_qname(ty: &ResolvedType) -> Option<&str> {
    match ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => Some(q.as_str()),
        _ => None,
    }
}

fn resolve_view_ref<'a>(
    ir: &'a UnifiedIr,
    module_name: &str,
    name: &str,
    explicit_mod: Option<&str>,
) -> Option<&'a IrView> {
    if let Some(m) = explicit_mod {
        return ir.visibility_cover.views.get(&format!("{m}.{name}"));
    }
    let local = format!("{module_name}.{name}");
    if let Some(v) = ir.visibility_cover.views.get(&local) {
        return Some(v);
    }
    ir.visibility_cover.views.values().find(|v| v.name == name)
}

fn resolve_named_entity_qname(ir: &UnifiedIr, ty_kind: &TypeExprKind) -> Option<String> {
    let raw = match ty_kind {
        TypeExprKind::Named(tr)
        | TypeExprKind::Ref(tr)
        | TypeExprKind::Owned { target: tr, .. } => tr.joined(),
        _ => return None,
    };
    if ir.object_model.entities.contains_key(&raw) || ir.object_model.arrows.contains_key(&raw) {
        return Some(raw);
    }
    let suffix = format!(".{raw}");
    ir.object_model
        .entities
        .keys()
        .chain(ir.object_model.arrows.keys())
        .find(|q| q.ends_with(&suffix))
        .cloned()
}

fn collect_view_field_refs(
    view: &IrView,
    ir: &UnifiedIr,
    out: &mut BTreeSet<(String, String)>,
    depth: usize,
) {
    if depth >= 32 {
        return;
    }
    let mut sub_entities = BTreeMap::new();
    for (pn, pt) in &view.params {
        if let Some(tq) = type_qname(pt) {
            sub_entities.insert(pn.clone(), tq.to_owned());
        }
    }
    collect_expr_field_refs(
        &view.raw_ast.body,
        ir,
        &view.module,
        &sub_entities,
        out,
        depth + 1,
    );
}

fn collect_expr_field_refs(
    expr: &Expr,
    ir: &UnifiedIr,
    module_name: &str,
    param_entities: &BTreeMap<String, String>,
    out: &mut BTreeSet<(String, String)>,
    depth: usize,
) {
    if depth >= 32 {
        return;
    }
    match &expr.kind {
        ExprKind::FieldAccess { target, field, .. } => {
            if let ExprKind::Var(pn) = &target.kind
                && let Some(tq) = param_entities.get(pn)
            {
                out.insert((tq.clone(), field.clone()));
            }
            collect_expr_field_refs(target, ir, module_name, param_entities, out, depth);
        }
        ExprKind::Var(name) => {
            if let Some(v) = resolve_view_ref(ir, module_name, name, None) {
                collect_view_field_refs(v, ir, out, depth);
            }
        }
        ExprKind::QualDecl(dref) => {
            if let Some(v) = resolve_view_ref(ir, module_name, &dref.name, dref.module.as_deref()) {
                collect_view_field_refs(v, ir, out, depth);
            }
        }
        ExprKind::Call { callee, args } => {
            match &callee.kind {
                ExprKind::Var(name) => {
                    if let Some(v) = resolve_view_ref(ir, module_name, name, None) {
                        collect_view_field_refs(v, ir, out, depth);
                    }
                }
                ExprKind::QualDecl(dref) => {
                    if let Some(v) =
                        resolve_view_ref(ir, module_name, &dref.name, dref.module.as_deref())
                    {
                        collect_view_field_refs(v, ir, out, depth);
                    }
                }
                _ => collect_expr_field_refs(callee, ir, module_name, param_entities, out, depth),
            }
            for a in args {
                collect_expr_field_refs(a, ir, module_name, param_entities, out, depth);
            }
        }
        ExprKind::Some(inner)
        | ExprKind::Annotated { expr: inner, .. }
        | ExprKind::Unary { expr: inner, .. }
        | ExprKind::Pow { base: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::OwnedAll { owner: inner, .. }
        | ExprKind::Count(inner)
        | ExprKind::Sum(inner)
        | ExprKind::Rem { expr: inner, .. } => {
            collect_expr_field_refs(inner, ir, module_name, param_entities, out, depth);
        }
        ExprKind::Binary { lhs, rhs, .. }
        | ExprKind::Index {
            target: lhs,
            index: rhs,
        } => {
            collect_expr_field_refs(lhs, ir, module_name, param_entities, out, depth);
            collect_expr_field_refs(rhs, ir, module_name, param_entities, out, depth);
        }
        ExprKind::Let { name, value, body } => {
            collect_expr_field_refs(value, ir, module_name, param_entities, out, depth);
            let mut next_env = param_entities.clone();
            if let ExprKind::Var(src) = &value.kind
                && let Some(tq) = param_entities.get(src)
            {
                next_env.insert(name.clone(), tq.clone());
            }
            collect_expr_field_refs(body, ir, module_name, &next_env, out, depth);
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_field_refs(cond, ir, module_name, param_entities, out, depth);
            collect_expr_field_refs(then_branch, ir, module_name, param_entities, out, depth);
            collect_expr_field_refs(else_branch, ir, module_name, param_entities, out, depth);
        }
        ExprKind::Tuple(xs) | ExprKind::ListLit(xs) | ExprKind::SetLit(xs) => {
            for x in xs {
                collect_expr_field_refs(x, ir, module_name, param_entities, out, depth);
            }
        }
        ExprKind::ListComp {
            elem, iter, filter, ..
        }
        | ExprKind::SetComp {
            elem, iter, filter, ..
        } => {
            collect_expr_field_refs(elem, ir, module_name, param_entities, out, depth);
            collect_expr_field_refs(iter, ir, module_name, param_entities, out, depth);
            if let Some(f) = filter {
                collect_expr_field_refs(f, ir, module_name, param_entities, out, depth);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_expr_field_refs(scrutinee, ir, module_name, param_entities, out, depth);
            for arm in arms {
                collect_expr_field_refs(&arm.body, ir, module_name, param_entities, out, depth);
            }
        }
        ExprKind::Quant {
            var, domain, body, ..
        } => {
            let mut next_env = param_entities.clone();
            match domain {
                QuantDomain::Collection(e) => {
                    collect_expr_field_refs(e, ir, module_name, param_entities, out, depth);
                }
                QuantDomain::Type(ty) => {
                    if let Some(tq) = resolve_named_entity_qname(ir, &ty.kind) {
                        next_env.insert(var.clone(), tq);
                    }
                }
            }
            collect_expr_field_refs(body, ir, module_name, &next_env, out, depth);
        }
        ExprKind::Unit
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Int(_)
        | ExprKind::Rat { .. }
        | ExprKind::Fp(_)
        | ExprKind::None
        | ExprKind::Ctor(_) => {}
    }
}

fn append_subject_equation_faces(
    b: &mut ComplexEqCtx<'_>,
    subj_opt: Option<(&str, &str, &archsig_ir::IrSubject)>,
) -> Result<(), DefectErr> {
    struct CoordInfo {
        sid: String,
        fname: String,
        cur_val: Option<FieldScalar>,
        allowed: bool,
    }

    let mut coord_names = Vec::new();
    let mut coords: Vec<CoordInfo> = Vec::new();
    let mut field_vars = BTreeMap::new();

    if let Some((pn, sid, subj)) = subj_opt {
        for (fname, fstate) in &subj.fields {
            let fty = match fstate {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            if !is_matching_scalar_ty(fty, b.domain) {
                continue;
            }
            let vname = format!("{sid}::{fname}");
            let cur_val = match fstate {
                FieldState::Known { value, .. } if *value != IrValue::Missing => {
                    match scalar_from_typed_ir_value(value, fty, b.domain) {
                        Some(lit) => Some(
                            FieldScalar::from_lit(&lit, b.domain)
                                .map_err(DefectErr::Inapplicable)?,
                        ),
                        None => return Err(DefectErr::Inapplicable("ring mismatch".to_owned())),
                    }
                }
                _ => None,
            };
            let allowed = b
                .allow_fields
                .contains(&(subj.type_qname.clone(), fname.clone()))
                && !b
                    .ch
                    .fixed_fields
                    .contains(&(subj.type_qname.clone(), fname.clone()));
            coord_names.push(vname.clone());
            coords.push(CoordInfo {
                sid: sid.to_owned(),
                fname: fname.clone(),
                cur_val,
                allowed,
            });
            field_vars.insert((pn.to_owned(), fname.clone()), PolyExpr::state(vname));
        }
    }

    let p_env = PolyLowerEnv {
        ir: b.ctx.ir,
        snapshot_id: Some(b.snap_id),
        module_name: &b.inv.module,
        domain: b.domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: b.inv.entity_params.iter().map(|(n, _)| n.clone()).collect(),
        field_vars,
        post_field_vars: BTreeMap::new(),
        arg_vars: BTreeMap::new(),
    };
    let polys = formula_to_poly_equations(&b.inv.raw_ast.body, &p_env)
        .map_err(|e| DefectErr::Inapplicable(e.message()))?;

    let subj_label = subj_opt.map(|(_, sid, _)| sid).unwrap_or("ground");
    for (eq_idx, eq) in polys.iter().enumerate() {
        let (coeffs_lit, rhs_lit) = poly_to_affine_row(eq, &coord_names, b.domain)
            .map_err(|e| DefectErr::Inapplicable(e.message()))?;
        let rhs = FieldScalar::from_lit(&rhs_lit, b.domain).map_err(DefectErr::Inapplicable)?;
        let mut lhs_eval = FieldScalar::zero(b.domain);
        let mut terms: Vec<(String, FieldScalar)> = Vec::new();
        let mut missing = BTreeSet::new();

        for (ci, clit) in coeffs_lit.iter().enumerate() {
            let c = FieldScalar::from_lit(clit, b.domain).map_err(DefectErr::Inapplicable)?;
            if c.is_zero() {
                continue;
            }
            let meta = &coords[ci];
            match &meta.cur_val {
                Some(x0) => lhs_eval = lhs_eval.add(&c.mul(x0)),
                None => {
                    missing.insert((b.snap_id.to_owned(), meta.sid.clone(), meta.fname.clone()));
                }
            }
            let ename = b.cb.ensure_var_edge(&meta.sid, &meta.fname, meta.allowed);
            terms.push((ename, c));
        }
        if !missing.is_empty() {
            return Err(DefectErr::Unobserved(missing));
        }
        let defect = lhs_eval.sub(&rhs);
        let defect_lit = defect.to_lit().map_err(DefectErr::Inapplicable)?;

        let (lhs_path, rhs_path) = if terms.is_empty() {
            (vec!["e_id".to_owned()], vec!["e_id".to_owned()])
        } else {
            let mut lpath = Vec::with_capacity(terms.len() * 2);
            lpath.push(terms[0].0.clone());
            for j in 0..terms.len() - 1 {
                let ratio = terms[j]
                    .1
                    .div(&terms[j + 1].1)
                    .map_err(DefectErr::Inapplicable)?;
                lpath.push(
                    b.cb.ensure_scale_edge(&ratio)
                        .map_err(DefectErr::Inapplicable)?,
                );
                lpath.push(terms[j + 1].0.clone());
            }
            lpath.push(
                b.cb.ensure_scale_edge(&terms[terms.len() - 1].1)
                    .map_err(DefectErr::Inapplicable)?,
            );
            let rpath = vec![
                b.cb.ensure_scale_edge(&terms[0].1)
                    .map_err(DefectErr::Inapplicable)?,
            ];
            (lpath, rpath)
        };

        *b.face_counter += 1;
        b.faces.push(OpenRepairFaceSpec {
            name: format!(
                "face_{}_{}_{subj_label}_{eq_idx}",
                *b.face_counter, b.inv.name
            ),
            lhs_path,
            rhs_path,
            fixed: false,
            defect: vec![defect_lit],
        });
    }
    Ok(())
}
