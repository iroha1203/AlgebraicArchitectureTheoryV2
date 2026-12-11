//! `verify` パス 4（`open_repair`）用の変数共有＋線形係数保存 2 セル複体ビルダー。

use crate::poly_lower::{
    PolyLowerEnv, formula_to_poly_equations, poly_to_affine_row, scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{CompileCtx, eval_err_to_ir};
use archsig_common::control::Checkpoint;
use archsig_eval::{EvalCtx, EvalError, EvalTrace, EvalVal, SlotKey, eval_expr};
use archsig_ir::{
    FieldState, InvariantRole, IrChange, IrInvariant, IrResult, IrValue, IrView, TypedExpr,
    TypedExprKind, UnifiedIr, visit_typed_expr,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::open_repair::{
    AmbientExtensionSpec, ClosedImpossibilitySpec, OpenRepairEdgeRole, OpenRepairEdgeSpec,
    OpenRepairFaceSpec,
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
    UnsupportedRing(String),
    Interrupted(archsig_common::control::Signal, String),
    Undetermined(Box<ComplexBuildUndet>),
}

pub(crate) struct ComplexBuildUndet {
    pub(crate) code: archsig_ir::UndeterminedCode,
    pub(crate) limit_info: Option<archsig_ir::ResourceLimitInfo>,
    pub(crate) detail: String,
    pub(crate) missing_slots: BTreeSet<SlotKey>,
    pub(crate) guarded_operations: Vec<String>,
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
            _ => Err(format!("scalar {lit} incompatible with {domain}")),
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
    vertices: Vec<String>,
    fixed_vertices: Vec<String>,
    edges: Vec<OpenRepairEdgeSpec>,
    extra_edges: Vec<OpenRepairEdgeSpec>,
    var_edges: BTreeMap<(String, String), String>,
    scale_edges: BTreeMap<FieldScalar, String>,
    ambient_mode: bool,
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
            base_vertex: base_vertex.clone(),
            vertices: vec![base_vertex.clone()],
            fixed_vertices: vec![base_vertex],
            edges: vec![e_id],
            extra_edges: Vec::new(),
            var_edges: BTreeMap::new(),
            scale_edges: BTreeMap::new(),
            ambient_mode: false,
        }
    }

    fn push_edge(&mut self, edge: OpenRepairEdgeSpec) {
        if self.ambient_mode {
            self.extra_edges.push(edge);
        } else {
            self.edges.push(edge);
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
        let base = self.base_vertex.clone();
        self.push_edge(OpenRepairEdgeSpec {
            name: ename.clone(),
            src: base.clone(),
            dst: base,
            role,
            allowed_local: Some(if self.ambient_mode { false } else { allowed }),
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
        let base = self.base_vertex.clone();
        self.push_edge(OpenRepairEdgeSpec {
            name: ename.clone(),
            src: base.clone(),
            dst: base,
            role: OpenRepairEdgeRole::Fixed,
            allowed_local: Some(false),
            allowed_ambient: Some(false),
            transport: Some(vec![vec![lit]]),
        });
        self.scale_edges.insert(c.clone(), ename.clone());
        Ok(ename)
    }

    fn snapshot_ambient_state(&self) -> AmbientBuilderCheckpoint {
        AmbientBuilderCheckpoint {
            var_edges: self.var_edges.clone(),
            scale_edges: self.scale_edges.clone(),
            extra_edges_len: self.extra_edges.len(),
        }
    }

    fn restore_ambient_state(&mut self, snap: AmbientBuilderCheckpoint) {
        self.var_edges = snap.var_edges;
        self.scale_edges = snap.scale_edges;
        self.extra_edges.truncate(snap.extra_edges_len);
    }
}

struct AmbientBuilderCheckpoint {
    var_edges: BTreeMap<(String, String), String>,
    scale_edges: BTreeMap<FieldScalar, String>,
    extra_edges_len: usize,
}

pub(crate) fn build_closed_complex(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    invs: &[&IrInvariant],
    domain: &CoeffDomain,
) -> IrResult<ComplexBuildOutcome> {
    if matches!(domain, CoeffDomain::Z) {
        return Ok(ComplexBuildOutcome::UnsupportedRing(
            "closed-scope 2-cell complex requires a field coefficient domain (Q or Fp); integer domain Z is not supported"
                .to_owned(),
        ));
    }

    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let allow_fields: BTreeSet<(String, String)> =
        ch.allows.iter().map(|a| a.type_field.clone()).collect();
    let mut cb = ComplexBuilder::new();
    let mut faces = Vec::new();
    let mut face_counter = 0usize;

    for inv in invs {
        if let Some(outcome) = collect_invariant_faces(
            &InvariantFaceCtx {
                ctx,
                snap_id,
                snap,
                ch,
                allow_fields: &allow_fields,
                domain,
            },
            inv,
            &mut InvariantFaceOut {
                cb: &mut cb,
                faces: &mut faces,
                face_counter: &mut face_counter,
            },
        )? {
            return Ok(outcome);
        }
    }

    if faces.is_empty() {
        return Ok(ComplexBuildOutcome::EmptyFiber);
    }

    let local_qnames: BTreeSet<&str> = invs.iter().map(|i| i.qname.as_str()).collect();
    cb.ambient_mode = true;
    let mut extra_faces = Vec::new();
    for amb_inv in ctx.ir.constraint_system.invariants.values() {
        if amb_inv.role != InvariantRole::Required || local_qnames.contains(amb_inv.qname.as_str())
        {
            continue;
        }
        let snap_state = cb.snapshot_ambient_state();
        let saved_fc = face_counter;
        let mut cand_faces = Vec::new();
        match collect_invariant_faces(
            &InvariantFaceCtx {
                ctx,
                snap_id,
                snap,
                ch,
                allow_fields: &allow_fields,
                domain,
            },
            amb_inv,
            &mut InvariantFaceOut {
                cb: &mut cb,
                faces: &mut cand_faces,
                face_counter: &mut face_counter,
            },
        ) {
            Ok(None) if !cand_faces.is_empty() => {
                extra_faces.extend(cand_faces);
            }
            Ok(Some(ComplexBuildOutcome::Interrupted(sig, detail))) => {
                return Ok(ComplexBuildOutcome::Interrupted(sig, detail));
            }
            Ok(Some(ComplexBuildOutcome::Undetermined(u))) => {
                return Ok(ComplexBuildOutcome::Undetermined(u));
            }
            Ok(Some(ComplexBuildOutcome::Unobserved(ms))) => {
                return Ok(ComplexBuildOutcome::Unobserved(ms));
            }
            Err(e) => return Err(e),
            Ok(_) => {
                cb.restore_ambient_state(snap_state);
                face_counter = saved_fc;
            }
        }
    }

    let ambient_extension = if !extra_faces.is_empty() {
        Some(AmbientExtensionSpec {
            extra_vertices: Vec::new(),
            extra_fixed_vertices: Vec::new(),
            extra_edges: cb.extra_edges,
            extra_faces,
        })
    } else {
        None
    };

    Ok(ComplexBuildOutcome::Ready(ClosedImpossibilitySpec {
        kernel_dim: 1,
        vertices: cb.vertices,
        fixed_vertices: cb.fixed_vertices,
        permission_inclusion: true,
        edges: cb.edges,
        faces,
        ambient_extension,
    }))
}

struct InvariantFaceCtx<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    snap: &'a archsig_ir::IrSnapshot,
    ch: &'a IrChange,
    allow_fields: &'a BTreeSet<(String, String)>,
    domain: &'a CoeffDomain,
}

struct InvariantFaceOut<'a> {
    cb: &'a mut ComplexBuilder,
    faces: &'a mut Vec<OpenRepairFaceSpec>,
    face_counter: &'a mut usize,
}

fn collect_invariant_faces(
    fctx: &InvariantFaceCtx<'_>,
    inv: &IrInvariant,
    out: &mut InvariantFaceOut<'_>,
) -> IrResult<Option<ComplexBuildOutcome>> {
    let InvariantFaceCtx {
        ctx,
        snap_id,
        snap,
        ch,
        allow_fields,
        domain,
    } = *fctx;
    let cb = &mut *out.cb;
    let faces = &mut *out.faces;
    let face_counter = &mut *out.face_counter;
    // `when g` が変更可能フィールド（`allow \ fix`）に依存する場合、無ガード多項式を要する
    // 代数バックエンドの適用条件違反（`law.md §2.5.3`）として `ApplicabilityConditionNotMet` を返す。
    if let Some(w) = &inv.when_expr {
        let mut when_fields = BTreeSet::new();
        collect_expr_field_refs(w, ctx.ir, &mut when_fields, 0);
        if when_fields
            .iter()
            .any(|tf| allow_fields.contains(tf) && !ch.fixed_fields.contains(tf))
        {
            return Ok(Some(ComplexBuildOutcome::Inapplicable(format!(
                "guarded invariant `{}` references mutable field(s) in `when` clause; requires bounded model checking",
                inv.qname
            ))));
        }
    }

    let subject_tuples: Vec<Vec<(&str, &str, &archsig_ir::IrSubject)>> =
        if inv.entity_params.is_empty() {
            vec![Vec::new()]
        } else {
            let mut acc: Vec<Vec<(&str, &str, &archsig_ir::IrSubject)>> = vec![Vec::new()];
            for (pn, pt) in &inv.entity_params {
                let Some(tq) = pt.target_qname() else {
                    return Ok(Some(ComplexBuildOutcome::Inapplicable(format!(
                        "invariant `{}` has non-entity parameter",
                        inv.qname
                    ))));
                };
                let candidates: Vec<(&str, &archsig_ir::IrSubject)> = snap
                    .subjects
                    .iter()
                    .filter(|(_, s)| s.type_qname == tq)
                    .map(|(sid, s)| (sid.as_str(), s.as_ref()))
                    .collect();
                let next_len = acc.len().saturating_mul(candidates.len());
                if next_len > ctx.ir.limits.max_enum_points {
                    return Ok(Some(ComplexBuildOutcome::Undetermined(Box::new(
                        ComplexBuildUndet {
                            code: archsig_ir::UndeterminedCode::ResourceLimitExceeded,
                            limit_info: Some(archsig_ir::ResourceLimitInfo::new(
                                "max_enum_points",
                                ctx.ir.limits.max_enum_points as u64,
                                next_len as u64,
                            )),
                            detail: format!(
                                "subject tuple count {next_len} exceeds max_enum_points={}",
                                ctx.ir.limits.max_enum_points
                            ),
                            missing_slots: BTreeSet::new(),
                            guarded_operations: Vec::new(),
                        },
                    ))));
                }
                let mut next = Vec::with_capacity(next_len);
                for prefix in &acc {
                    for &(sid, s) in &candidates {
                        let mut row = prefix.clone();
                        row.push((pn.as_str(), sid, s));
                        next.push(row);
                    }
                }
                acc = next;
            }
            acc
        };

    for subj_tuple in subject_tuples {
        if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
            return Ok(Some(ComplexBuildOutcome::Interrupted(
                sig,
                format!("open_repair interrupted at `{}`", inv.qname),
            )));
        }

        if let Some(w) = &inv.when_expr {
            let ectx = EvalCtx {
                ir: ctx.ir,
                snapshot_id: snap_id,
                overlay: None,
                post_overlay: None,
                control: Some(ctx.control),
                excluded_subjects: None,
            };
            let mut env_eval = BTreeMap::new();
            for &(pn, sid, _) in &subj_tuple {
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
                    return Ok(Some(ComplexBuildOutcome::Interrupted(signal, detail)));
                }
                Err(EvalError::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                    guarded_operations,
                }) => {
                    return Ok(Some(ComplexBuildOutcome::Undetermined(Box::new(
                        ComplexBuildUndet {
                            code,
                            limit_info,
                            detail,
                            missing_slots,
                            guarded_operations,
                        },
                    ))));
                }
                Err(e) => return Err(eval_err_to_ir(e)),
            };
            match when_res {
                EvalVal::Known(IrValue::Bool(false)) => continue,
                EvalVal::Unknown { missing_slots } => {
                    return Ok(Some(ComplexBuildOutcome::Unobserved(missing_slots)));
                }
                _ => {}
            }
        }

        let mut bend = ComplexEqCtx {
            ctx,
            snap_id,
            inv,
            domain,
            allow_fields,
            ch,
            cb,
            faces,
            face_counter,
        };
        match append_subject_equation_faces(&mut bend, &subj_tuple) {
            Ok(()) => {}
            Err(DefectErr::Interrupted(sig, detail)) => {
                return Ok(Some(ComplexBuildOutcome::Interrupted(sig, detail)));
            }
            Err(DefectErr::Undetermined(u)) => {
                return Ok(Some(ComplexBuildOutcome::Undetermined(u)));
            }
            Err(DefectErr::UnsupportedRing(reason)) => {
                return Ok(Some(ComplexBuildOutcome::UnsupportedRing(reason)));
            }
            Err(DefectErr::Unobserved(ms)) => return Ok(Some(ComplexBuildOutcome::Unobserved(ms))),
            Err(DefectErr::Inapplicable(reason)) => {
                return Ok(Some(ComplexBuildOutcome::Inapplicable(reason)));
            }
        }
    }
    Ok(None)
}

enum DefectErr {
    Interrupted(archsig_common::control::Signal, String),
    Undetermined(Box<ComplexBuildUndet>),
    UnsupportedRing(String),
    Unobserved(BTreeSet<SlotKey>),
    Inapplicable(String),
}

fn poly_lower_err_to_defect_err(
    snap_id: &str,
    err: crate::poly_lower::PolyLowerError,
) -> DefectErr {
    use crate::poly_lower::PolyLowerError;
    match err {
        PolyLowerError::Cancelled { signal, detail } => DefectErr::Interrupted(signal, detail),
        PolyLowerError::ResourceLimitExceeded { info, detail } => {
            DefectErr::Undetermined(Box::new(ComplexBuildUndet {
                code: archsig_ir::UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(info),
                detail,
                missing_slots: BTreeSet::new(),
                guarded_operations: Vec::new(),
            }))
        }
        PolyLowerError::Unobserved(slots) => DefectErr::Unobserved(
            crate::shigure_bridge::raw_slots_to_keys(Some(snap_id), &slots),
        ),
        PolyLowerError::UnsupportedCoeffDomain(detail) => DefectErr::UnsupportedRing(detail),
        PolyLowerError::NonPolynomial(detail)
        | PolyLowerError::EqualityExpected(detail)
        | PolyLowerError::Nonlinear(detail) => DefectErr::Inapplicable(detail),
    }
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

fn collect_view_field_refs(
    view: &IrView,
    ir: &UnifiedIr,
    out: &mut BTreeSet<(String, String)>,
    depth: usize,
) {
    if depth >= 32 {
        return;
    }
    collect_expr_field_refs(&view.body, ir, out, depth + 1);
}

fn collect_expr_field_refs(
    expr: &TypedExpr,
    ir: &UnifiedIr,
    out: &mut BTreeSet<(String, String)>,
    depth: usize,
) {
    if depth >= 32 {
        return;
    }
    let mut called_views = Vec::new();
    visit_typed_expr(expr, &mut |node| match &node.kind {
        TypedExprKind::FieldAccess {
            owner_type_qname,
            field,
            ..
        } => {
            if !owner_type_qname.is_empty() {
                out.insert((owner_type_qname.clone(), field.clone()));
            }
        }
        TypedExprKind::ViewCall { view_qname, .. } => {
            called_views.push(view_qname.clone());
        }
        _ => {}
    });
    for vq in called_views {
        if let Some(v) = ir.visibility_cover.views.get(&vq) {
            collect_view_field_refs(v, ir, out, depth);
        }
    }
}

fn append_subject_equation_faces(
    b: &mut ComplexEqCtx<'_>,
    subj_tuple: &[(&str, &str, &archsig_ir::IrSubject)],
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

    for &(pn, sid, subj) in subj_tuple {
        for (fname, fstate) in &subj.fields {
            let fty = match fstate {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            if !is_matching_scalar_ty(fty, b.domain) {
                continue;
            }
            let vname = format!("{pn}::{sid}::{fname}");
            let cur_val = match fstate {
                FieldState::Known { value, .. } => {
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
        domain: b.domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: b.inv.entity_params.iter().map(|(n, _)| n.clone()).collect(),
        field_vars,
        post_field_vars: BTreeMap::new(),
        arg_vars: BTreeMap::new(),
    };
    let polys = formula_to_poly_equations(&b.inv.body, &p_env)
        .map_err(|e| poly_lower_err_to_defect_err(b.snap_id, e))?;

    let subj_label = if subj_tuple.is_empty() {
        "ground".to_owned()
    } else {
        subj_tuple
            .iter()
            .map(|(_, sid, _)| *sid)
            .collect::<Vec<_>>()
            .join("_")
    };
    for (eq_idx, eq) in polys.iter().enumerate() {
        let (coeffs_lit, rhs_lit) =
            crate::shigure_bridge::run_shigure_guarded(b.ctx.ir, b.ctx.control, || {
                poly_to_affine_row(eq, &coord_names, b.domain)
            })
            .map_err(|e| match e {
                EvalError::Interrupted { signal, detail } => DefectErr::Interrupted(signal, detail),
                EvalError::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                    guarded_operations,
                    ..
                } => DefectErr::Undetermined(Box::new(ComplexBuildUndet {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                    guarded_operations,
                })),
                other => DefectErr::Inapplicable(other.to_string()),
            })?
            .map_err(|e| poly_lower_err_to_defect_err(b.snap_id, e))?;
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
                    missing.insert(archsig_eval::SlotKey::new(
                        b.snap_id,
                        &meta.sid,
                        &meta.fname,
                    ));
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
