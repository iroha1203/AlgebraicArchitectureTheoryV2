//! AAT 第11章 §11.12 定理 11.24（閉部分表示からの外部非依存不能証拠と引き戻し検算）。

use super::open_repair::{OpenRepairField, convert_lit, map_algebra_err};
use crate::ShigureLimits;
use crate::algebra::artin::{AffineSolutionField, rref_field, solve_affine_field};
use crate::control::check_cancelled;
use crate::ir::open_repair::{
    ClosedImpossibilitySpec, OpenRepairEdgeRole, OpenRepairEdgeSpec, OpenRepairFaceSpec,
};
use crate::ir::provenance::MathClause;
use crate::ir::result::open_repair::ClosedImpossibilityDetail;
use crate::ir::result::{ApplicabilityCheck, ReevalCheck, SilenceReason};
use crate::ir::term::CoeffDomain;
use crate::limits::ShigureLimitsExt;
use std::collections::{BTreeMap, BTreeSet};

fn local_allowed(e: &OpenRepairEdgeSpec) -> bool {
    match e.role {
        OpenRepairEdgeRole::Fixed => false,
        OpenRepairEdgeRole::AlwaysAllowed => e.allowed_local.unwrap_or(true),
        OpenRepairEdgeRole::Candidate => e.allowed_local.unwrap_or(false),
    }
}

fn ambient_allowed(e: &OpenRepairEdgeSpec) -> bool {
    match e.role {
        OpenRepairEdgeRole::Fixed => false,
        OpenRepairEdgeRole::AlwaysAllowed | OpenRepairEdgeRole::Candidate => {
            e.allowed_ambient.unwrap_or_else(|| local_allowed(e))
        }
    }
}

fn mat_id<C: OpenRepairField>(d: usize, zero: &C) -> Vec<Vec<C>> {
    let z = zero.zero_like();
    let o = zero.one_like();
    (0..d)
        .map(|r| {
            (0..d)
                .map(|c| if r == c { o.clone() } else { z.clone() })
                .collect()
        })
        .collect()
}

fn mat_mul_field<C: OpenRepairField>(
    a: &[Vec<C>],
    b: &[Vec<C>],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    let d = a.len();
    let z = zero.zero_like();
    let mut out = vec![vec![z; d]; d];
    for i in 0..d {
        for j in 0..d {
            let mut acc = zero.zero_like();
            for (k, b_row) in b.iter().enumerate() {
                let prod = a[i][k].mul_ref(&b_row[j]);
                acc = acc.add_ref(&prod);
            }
            limits
                .check_coeff(&acc, "open_repair mat_mul")
                .map_err(map_algebra_err)?;
            out[i][j] = acc;
        }
    }
    Ok(out)
}

fn mat_vec_field<C: OpenRepairField>(
    m: &[Vec<C>],
    v: &[C],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Vec<C>, SilenceReason> {
    let mut out = Vec::with_capacity(m.len());
    for row in m {
        let mut acc = zero.zero_like();
        for (a, b) in row.iter().zip(v) {
            acc = acc.add_ref(&a.mul_ref(b));
        }
        limits
            .check_coeff(&acc, "open_repair mat_vec")
            .map_err(map_algebra_err)?;
        out.push(acc);
    }
    Ok(out)
}

fn parse_edge_transport<C: OpenRepairField>(
    edge: &OpenRepairEdgeSpec,
    d: usize,
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    let mat = match &edge.transport {
        Some(rows) => {
            let mut out = Vec::with_capacity(d);
            for row in rows {
                let mut r = Vec::with_capacity(d);
                for lit in row {
                    let val: C = convert_lit(lit, domain)?;
                    limits
                        .check_coeff(&val, "open_repair transport")
                        .map_err(map_algebra_err)?;
                    r.push(val);
                }
                out.push(r);
            }
            out
        }
        None => mat_id(d, zero),
    };
    let rref = rref_field(&mat, d, zero).map_err(map_algebra_err)?;
    if rref.rank != d {
        let msg = format!("edge `{}` transport matrix is singular", edge.name);
        checks.push(ApplicabilityCheck::failed(
            "invertible_kernel_transport",
            MathClause::AatCh11Thm11Dot24,
            &msg,
        ));
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "invertible_kernel_transport".to_owned(),
            detail: msg,
        });
    }
    Ok(mat)
}

struct PreparedAmbientExtension<C: OpenRepairField> {
    edges_all: Vec<OpenRepairEdgeSpec>,
    transports: BTreeMap<String, Vec<Vec<C>>>,
    allowed: Vec<String>,
    faces: Vec<OpenRepairFaceSpec>,
    defects: BTreeMap<String, Vec<C>>,
    non_fixed: Vec<String>,
}

struct AmbientPrepCtx<'a, C: OpenRepairField> {
    ci: &'a ClosedImpossibilitySpec,
    total_local_cells: usize,
    transports: &'a BTreeMap<String, Vec<Vec<C>>>,
    fixed_verts: &'a BTreeSet<String>,
    defects: &'a BTreeMap<String, Vec<C>>,
    non_fixed_faces: &'a [String],
    domain: &'a CoeffDomain,
    d: usize,
    zero: &'a C,
    limits: &'a ShigureLimits,
}

fn prepare_ambient_extension<C: OpenRepairField>(
    ext: &crate::ir::open_repair::AmbientExtensionSpec,
    ctx: &AmbientPrepCtx<'_, C>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<PreparedAmbientExtension<C>, SilenceReason> {
    let total_amb_cells = ctx.total_local_cells
        + ext.extra_vertices.len()
        + ext.extra_edges.len()
        + ext.extra_faces.len();
    if total_amb_cells > ctx.limits.max_open_repair_cells {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_open_repair_cells".to_owned(),
            limit: ctx.limits.max_open_repair_cells as u64,
            observed: total_amb_cells as u64,
            detail: format!(
                "ambient cell count {total_amb_cells} exceeds limit ({})",
                ctx.limits.max_open_repair_cells
            ),
        });
    }
    let mut edges_all = ctx.ci.edges.clone();
    edges_all.extend(ext.extra_edges.iter().cloned());
    let edge_map: BTreeMap<String, &OpenRepairEdgeSpec> =
        edges_all.iter().map(|e| (e.name.clone(), e)).collect();
    let mut transports = ctx.transports.clone();
    let mut allowed = Vec::new();
    for e in &ctx.ci.edges {
        if ambient_allowed(e) {
            allowed.push(e.name.clone());
        }
    }
    for e in &ext.extra_edges {
        let t = parse_edge_transport(e, ctx.d, ctx.domain, ctx.zero, ctx.limits, checks)?;
        transports.insert(e.name.clone(), t);
        if ambient_allowed(e) {
            allowed.push(e.name.clone());
        }
    }
    let mut fixed = ctx.fixed_verts.clone();
    fixed.extend(ext.extra_fixed_vertices.iter().cloned());
    let fctx = FaceValidationCtx {
        edge_map: &edge_map,
        transports: &transports,
        fixed_verts: &fixed,
        domain: ctx.domain,
        d: ctx.d,
        zero: ctx.zero,
        limits: ctx.limits,
    };
    let (extra_defects, extra_non_fixed) = validate_faces(&ext.extra_faces, &fctx, checks)?;
    let mut faces = ctx.ci.faces.clone();
    faces.extend(ext.extra_faces.iter().cloned());
    let mut defects = ctx.defects.clone();
    defects.extend(extra_defects);
    let mut non_fixed = ctx.non_fixed_faces.to_vec();
    non_fixed.extend(extra_non_fixed);
    Ok(PreparedAmbientExtension {
        edges_all,
        transports,
        allowed,
        faces,
        defects,
        non_fixed,
    })
}

fn path_transport<C: OpenRepairField>(
    path: &[String],
    transports: &BTreeMap<String, Vec<Vec<C>>>,
    d: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    let mut acc = mat_id(d, zero);
    for eid in path {
        let Some(m) = transports.get(eid) else {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "closed_subpresentation".to_owned(),
                detail: format!("path references unknown edge `{eid}`"),
            });
        };
        acc = mat_mul_field(m, &acc, zero, limits)?;
    }
    Ok(acc)
}

fn eval_path_correction<C: OpenRepairField>(
    path: &[String],
    h: &BTreeMap<String, Vec<C>>,
    transports: &BTreeMap<String, Vec<Vec<C>>>,
    d: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Vec<C>, SilenceReason> {
    let mut acc = vec![zero.zero_like(); d];
    for eid in path {
        let Some(t_e) = transports.get(eid) else {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "closed_subpresentation".to_owned(),
                detail: format!("unknown edge `{eid}` in path correction"),
            });
        };
        acc = mat_vec_field(t_e, &acc, zero, limits)?;
        if let Some(h_e) = h.get(eid) {
            for (dst, add) in acc.iter_mut().zip(h_e) {
                *dst = dst.add_ref(add);
                limits
                    .check_coeff(dst, "open_repair T_w(h)")
                    .map_err(map_algebra_err)?;
            }
        }
    }
    Ok(acc)
}

struct ComplexData<'a, C: OpenRepairField> {
    faces: &'a [OpenRepairFaceSpec],
    edge_map: &'a BTreeMap<String, &'a OpenRepairEdgeSpec>,
    transports: &'a BTreeMap<String, Vec<Vec<C>>>,
    defects: &'a BTreeMap<String, Vec<C>>,
    allowed_edges: &'a [String],
    d: usize,
}

type ValidatedFaces<C> = (BTreeMap<String, Vec<C>>, Vec<String>);

struct FaceValidationCtx<'a, C: OpenRepairField> {
    edge_map: &'a BTreeMap<String, &'a OpenRepairEdgeSpec>,
    transports: &'a BTreeMap<String, Vec<Vec<C>>>,
    fixed_verts: &'a BTreeSet<String>,
    domain: &'a CoeffDomain,
    d: usize,
    zero: &'a C,
    limits: &'a ShigureLimits,
}

fn validate_faces<C: OpenRepairField>(
    faces: &[OpenRepairFaceSpec],
    ctx: &FaceValidationCtx<'_, C>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<ValidatedFaces<C>, SilenceReason> {
    let mut defects = BTreeMap::new();
    let mut non_fixed_faces = Vec::new();
    for f in faces {
        check_cancelled("open_repair_validate_faces").map_err(map_algebra_err)?;
        let lhs_t = path_transport(&f.lhs_path, ctx.transports, ctx.d, ctx.zero, ctx.limits)?;
        let rhs_t = path_transport(&f.rhs_path, ctx.transports, ctx.d, ctx.zero, ctx.limits)?;
        if lhs_t != rhs_t {
            let msg = format!(
                "face `{}` transport along lhs and rhs paths disagree",
                f.name
            );
            checks.push(ApplicabilityCheck::failed(
                "face_transport_consistency",
                MathClause::AatCh11Thm11Dot24,
                &msg,
            ));
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "face_transport_consistency".to_owned(),
                detail: msg,
            });
        }
        let mut def_vec = Vec::with_capacity(ctx.d);
        for lit in &f.defect {
            let c: C = convert_lit(lit, ctx.domain)?;
            ctx.limits
                .check_coeff(&c, "open_repair defect")
                .map_err(map_algebra_err)?;
            def_vec.push(c);
        }
        if f.fixed {
            for eid in f.lhs_path.iter().chain(f.rhs_path.iter()) {
                let Some(e) = ctx.edge_map.get(eid) else {
                    return Err(SilenceReason::ApplicabilityConditionNotMet {
                        condition: "closed_subpresentation".to_owned(),
                        detail: format!("fixed face `{}` uses unknown edge `{eid}`", f.name),
                    });
                };
                if e.role != OpenRepairEdgeRole::Fixed
                    || !ctx.fixed_verts.contains(&e.src)
                    || !ctx.fixed_verts.contains(&e.dst)
                {
                    let msg = format!(
                        "fixed face `{}` references non-fixed edge `{}` or vertex",
                        f.name, e.name
                    );
                    checks.push(ApplicabilityCheck::failed(
                        "fixed_face_zero_defect",
                        MathClause::AatCh11Thm11Dot24,
                        &msg,
                    ));
                    return Err(SilenceReason::ApplicabilityConditionNotMet {
                        condition: "fixed_face_zero_defect".to_owned(),
                        detail: msg,
                    });
                }
            }
            if def_vec.iter().any(|x| !x.coeff_is_zero()) {
                let msg = format!("fixed face `{}` has nonzero defect", f.name);
                checks.push(ApplicabilityCheck::failed(
                    "fixed_face_zero_defect",
                    MathClause::AatCh11Thm11Dot24,
                    &msg,
                ));
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: "fixed_face_zero_defect".to_owned(),
                    detail: msg,
                });
            }
        } else {
            non_fixed_faces.push(f.name.clone());
        }
        defects.insert(f.name.clone(), def_vec);
    }
    Ok((defects, non_fixed_faces))
}

fn assemble_d1_matrix<C: OpenRepairField>(
    data: &ComplexData<'_, C>,
    non_fixed_faces: &[String],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<(Vec<Vec<C>>, Vec<C>), SilenceReason> {
    let m = non_fixed_faces.len() * data.d;
    let n = data.allowed_edges.len() * data.d;
    let mut matrix = vec![vec![zero.zero_like(); n]; m];
    let mut neg_delta = Vec::with_capacity(m);

    let face_by_name: BTreeMap<&str, &OpenRepairFaceSpec> =
        data.faces.iter().map(|f| (f.name.as_str(), f)).collect();
    for fname in non_fixed_faces {
        if let Some(dv) = data.defects.get(fname) {
            for val in dv {
                neg_delta.push(val.neg_ref());
            }
        }
    }

    for (e_idx, eid) in data.allowed_edges.iter().enumerate() {
        for coord in 0..data.d {
            check_cancelled("open_repair_assemble_d1").map_err(map_algebra_err)?;
            let mut unit_vec = vec![zero.zero_like(); data.d];
            unit_vec[coord] = zero.one_like();
            let mut h_map = BTreeMap::new();
            h_map.insert(eid.clone(), unit_vec);
            let col = e_idx * data.d + coord;
            for (f_idx, fname) in non_fixed_faces.iter().enumerate() {
                let Some(f) = face_by_name.get(fname.as_str()) else {
                    continue;
                };
                let lhs_c = eval_path_correction(
                    &f.lhs_path,
                    &h_map,
                    data.transports,
                    data.d,
                    zero,
                    limits,
                )?;
                let rhs_c = eval_path_correction(
                    &f.rhs_path,
                    &h_map,
                    data.transports,
                    data.d,
                    zero,
                    limits,
                )?;
                for row_off in 0..data.d {
                    let diff = lhs_c[row_off].sub_ref(&rhs_c[row_off]);
                    limits
                        .check_coeff(&diff, "open_repair d1 entry")
                        .map_err(map_algebra_err)?;
                    matrix[f_idx * data.d + row_off][col] = diff;
                }
            }
        }
    }
    let _ = data.edge_map;
    Ok((matrix, neg_delta))
}

fn verify_repair_solution<C: OpenRepairField>(
    data: &ComplexData<'_, C>,
    non_fixed_faces: &[String],
    h_map: &BTreeMap<String, Vec<C>>,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<bool, SilenceReason> {
    let face_by_name: BTreeMap<&str, &OpenRepairFaceSpec> =
        data.faces.iter().map(|f| (f.name.as_str(), f)).collect();
    for fname in non_fixed_faces {
        let Some(f) = face_by_name.get(fname.as_str()) else {
            return Ok(false);
        };
        let Some(dv) = data.defects.get(fname) else {
            return Ok(false);
        };
        let lhs_c =
            eval_path_correction(&f.lhs_path, h_map, data.transports, data.d, zero, limits)?;
        let rhs_c =
            eval_path_correction(&f.rhs_path, h_map, data.transports, data.d, zero, limits)?;
        for (i, d_i) in dv.iter().enumerate() {
            let res = d_i.add_ref(&lhs_c[i]).sub_ref(&rhs_c[i]);
            if !res.coeff_is_zero() {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn verify_dual_functional<C: OpenRepairField>(
    data: &ComplexData<'_, C>,
    non_fixed_faces: &[String],
    lambda_map: &BTreeMap<String, Vec<C>>,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<bool, SilenceReason> {
    let face_by_name: BTreeMap<&str, &OpenRepairFaceSpec> =
        data.faces.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut delta_pair = zero.zero_like();
    for fname in non_fixed_faces {
        let (Some(lv), Some(dv)) = (lambda_map.get(fname), data.defects.get(fname)) else {
            return Ok(false);
        };
        for (a, b) in lv.iter().zip(dv) {
            delta_pair = delta_pair.add_ref(&a.mul_ref(b));
        }
    }
    if delta_pair != zero.one_like() {
        return Ok(false);
    }

    for eid in data.allowed_edges {
        for coord in 0..data.d {
            check_cancelled("open_repair_verify_dual").map_err(map_algebra_err)?;
            let mut unit = vec![zero.zero_like(); data.d];
            unit[coord] = zero.one_like();
            let mut h_map = BTreeMap::new();
            h_map.insert(eid.clone(), unit);
            let mut col_pair = zero.zero_like();
            for fname in non_fixed_faces {
                let (Some(f), Some(lv)) = (face_by_name.get(fname.as_str()), lambda_map.get(fname))
                else {
                    return Ok(false);
                };
                let lhs_c = eval_path_correction(
                    &f.lhs_path,
                    &h_map,
                    data.transports,
                    data.d,
                    zero,
                    limits,
                )?;
                let rhs_c = eval_path_correction(
                    &f.rhs_path,
                    &h_map,
                    data.transports,
                    data.d,
                    zero,
                    limits,
                )?;
                for (i, l_i) in lv.iter().enumerate() {
                    let diff = lhs_c[i].sub_ref(&rhs_c[i]);
                    col_pair = col_pair.add_ref(&l_i.mul_ref(&diff));
                }
            }
            if !col_pair.coeff_is_zero() {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

pub(super) fn solve_closed_impossibility<C: OpenRepairField>(
    ci: &ClosedImpossibilitySpec,
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<ClosedImpossibilityDetail, SilenceReason> {
    let d = ci.kernel_dim;
    let total_local_cells = ci.vertices.len() + ci.edges.len() + ci.faces.len();
    if total_local_cells > limits.max_open_repair_cells {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_open_repair_cells".to_owned(),
            limit: limits.max_open_repair_cells as u64,
            observed: total_local_cells as u64,
            detail: format!(
                "local cell count {total_local_cells} exceeds limit ({})",
                limits.max_open_repair_cells
            ),
        });
    }

    if !ci.permission_inclusion {
        let msg = "permission_inclusion is explicitly false: ambient repair can alter locally forbidden edges".to_owned();
        checks.push(ApplicabilityCheck::failed(
            "permission_inclusion",
            MathClause::AatCh11Thm11Dot24,
            &msg,
        ));
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "permission_inclusion".to_owned(),
            detail: msg,
        });
    }
    for e in &ci.edges {
        if ambient_allowed(e) && !local_allowed(e) {
            let msg = format!(
                "edge `{}` is allowed in ambient presentation but forbidden locally (violates r^1(C^1_{{F,S_F}}) <= C^1_{{C,S_C}})",
                e.name
            );
            checks.push(ApplicabilityCheck::failed(
                "permission_inclusion",
                MathClause::AatCh11Thm11Dot24,
                &msg,
            ));
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "permission_inclusion".to_owned(),
                detail: msg,
            });
        }
    }
    checks.push(ApplicabilityCheck::passed(
        "permission_inclusion",
        MathClause::AatCh11Thm11Dot24,
    ));

    let edge_map: BTreeMap<String, &OpenRepairEdgeSpec> =
        ci.edges.iter().map(|e| (e.name.clone(), e)).collect();
    let mut transports = BTreeMap::new();
    let mut local_allowed_edges = Vec::new();
    for e in &ci.edges {
        let t = parse_edge_transport(e, d, domain, zero, limits, checks)?;
        transports.insert(e.name.clone(), t);
        if local_allowed(e) {
            local_allowed_edges.push(e.name.clone());
        }
    }

    let fixed_verts: BTreeSet<String> = ci.fixed_vertices.iter().cloned().collect();
    let fctx = FaceValidationCtx {
        edge_map: &edge_map,
        transports: &transports,
        fixed_verts: &fixed_verts,
        domain,
        d,
        zero,
        limits,
    };
    let (defects, non_fixed_faces) = validate_faces(&ci.faces, &fctx, checks)?;
    let prepared_ext = match &ci.ambient_extension {
        Some(ext) => {
            let prep_ctx = AmbientPrepCtx {
                ci,
                total_local_cells,
                transports: &transports,
                fixed_verts: &fixed_verts,
                defects: &defects,
                non_fixed_faces: &non_fixed_faces,
                domain,
                d,
                zero,
                limits,
            };
            Some(prepare_ambient_extension(ext, &prep_ctx, checks)?)
        }
        None => None,
    };
    checks.push(ApplicabilityCheck::passed(
        "invertible_kernel_transport",
        MathClause::AatCh11Thm11Dot24,
    ));
    checks.push(ApplicabilityCheck::passed(
        "face_transport_consistency",
        MathClause::AatCh11Thm11Dot24,
    ));
    checks.push(ApplicabilityCheck::passed(
        "fixed_face_zero_defect",
        MathClause::AatCh11Thm11Dot24,
    ));

    let local_data = ComplexData {
        faces: &ci.faces,
        edge_map: &edge_map,
        transports: &transports,
        defects: &defects,
        allowed_edges: &local_allowed_edges,
        d,
    };
    let (mat, neg_delta) = assemble_d1_matrix(&local_data, &non_fixed_faces, zero, limits)?;
    let sol = solve_affine_field(&mat, &neg_delta, local_allowed_edges.len() * d, zero)
        .map_err(map_algebra_err)?;

    match sol {
        AffineSolutionField::Consistent {
            particular,
            verified,
            ..
        } => {
            let mut h_map = BTreeMap::new();
            let mut h_str = BTreeMap::new();
            for (idx, eid) in local_allowed_edges.iter().enumerate() {
                let slice = particular[idx * d..(idx + 1) * d].to_vec();
                h_str.insert(eid.clone(), slice.iter().map(C::fmt_elem).collect());
                h_map.insert(eid.clone(), slice);
            }
            let direct_ok = verified
                && verify_repair_solution(&local_data, &non_fixed_faces, &h_map, zero, limits)?;
            Ok(ClosedImpossibilityDetail {
                impossibility_confirmed: false,
                permission_inclusion_satisfied: true,
                non_fixed_face_count: non_fixed_faces.len(),
                allowed_edge_count: local_allowed_edges.len(),
                dual_functional: None,
                dual_pairing: None,
                local_repair: Some(h_str),
                ambient_pullback_verified: None,
                reevaluation: ReevalCheck {
                    checked: true,
                    matched: direct_ok,
                    detail: if direct_ok {
                        "local repair directly satisfies delta_C + d_C^1(h) = 0".to_owned()
                    } else {
                        "local repair failed direct reevaluation".to_owned()
                    },
                },
            })
        }
        AffineSolutionField::Inconsistent {
            certificate,
            verified,
        } => {
            let mut delta_dot = zero.zero_like();
            for (fname_idx, fname) in non_fixed_faces.iter().enumerate() {
                let Some(dv) = defects.get(fname) else {
                    continue;
                };
                for (i, d_i) in dv.iter().enumerate() {
                    let row_i = fname_idx * d + i;
                    delta_dot = delta_dot.add_ref(&certificate[row_i].mul_ref(d_i));
                }
            }
            let Some(inv) = delta_dot.coeff_inv() else {
                return Err(SilenceReason::FiniteEnumerationOutOfScope {
                    detail: "dual functional pairing is unexpectedly zero".to_owned(),
                });
            };
            let mut lambda_map = BTreeMap::new();
            let mut lambda_str = BTreeMap::new();
            for (fname_idx, fname) in non_fixed_faces.iter().enumerate() {
                let mut vec_c = Vec::with_capacity(d);
                let mut vec_s = Vec::with_capacity(d);
                for i in 0..d {
                    let val = certificate[fname_idx * d + i].mul_ref(&inv);
                    limits
                        .check_coeff(&val, "open_repair lambda")
                        .map_err(map_algebra_err)?;
                    vec_s.push(val.fmt_elem());
                    vec_c.push(val);
                }
                lambda_map.insert(fname.clone(), vec_c);
                lambda_str.insert(fname.clone(), vec_s);
            }
            let local_ok = verified
                && verify_dual_functional(
                    &local_data,
                    &non_fixed_faces,
                    &lambda_map,
                    zero,
                    limits,
                )?;

            let ambient_pullback_verified = if let Some(ext_data) = &prepared_ext {
                let amb_edge_map: BTreeMap<String, &OpenRepairEdgeSpec> = ext_data
                    .edges_all
                    .iter()
                    .map(|e| (e.name.clone(), e))
                    .collect();
                let mut pullback_map = lambda_map.clone();
                for ef in &ext_data.non_fixed {
                    pullback_map
                        .entry(ef.clone())
                        .or_insert_with(|| vec![zero.zero_like(); d]);
                }
                let amb_data = ComplexData {
                    faces: &ext_data.faces,
                    edge_map: &amb_edge_map,
                    transports: &ext_data.transports,
                    defects: &ext_data.defects,
                    allowed_edges: &ext_data.allowed,
                    d,
                };
                Some(verify_dual_functional(
                    &amb_data,
                    &ext_data.non_fixed,
                    &pullback_map,
                    zero,
                    limits,
                )?)
            } else {
                None
            };

            let matched = local_ok && ambient_pullback_verified.unwrap_or(true);
            Ok(ClosedImpossibilityDetail {
                impossibility_confirmed: true,
                permission_inclusion_satisfied: true,
                non_fixed_face_count: non_fixed_faces.len(),
                allowed_edge_count: local_allowed_edges.len(),
                dual_functional: Some(lambda_str),
                dual_pairing: Some(zero.one_like().fmt_elem()),
                local_repair: None,
                ambient_pullback_verified,
                reevaluation: ReevalCheck {
                    checked: true,
                    matched,
                    detail: if matched {
                        "dual functional lambda satisfies lambda d^1(C^1) = 0 and lambda(delta_C) = 1".to_owned()
                    } else {
                        "dual functional failed direct verification".to_owned()
                    },
                },
            })
        }
    }
}
