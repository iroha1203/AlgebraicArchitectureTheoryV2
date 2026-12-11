//! AAT 第20章後半（§20.9–20.11: 設定 20.18・定理 20.19・構成 20.21・定理 20.22・設定 20.24・定理 20.25・命題 20.26）の検証済み IR。

use crate::algebra::scalar::Rat;
use crate::ir::provenance::Provenance;
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::ir::validate::{
    ProvenancePolicy, TaskHeader, ValidationCtx, ValidationError, validate_nonempty_provenance,
    validate_scalar_lit,
};
use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VisibilitySupportKind {
    PrimitiveCondition,
    LawSupport,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilitySupportSpec {
    pub kind: VisibilitySupportKind,
    pub id: String,
    pub support: Vec<String>,
    pub patch: String,
}

// ---- 1. 有限表モード ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilityTableRowSpec {
    pub id: String,
    pub values: Vec<String>,
    pub eval: Vec<String>,
    pub ok: bool,
    pub pub_vals: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilityTablePatchSpec {
    pub id: String,
    pub coords: Vec<String>,
    pub rows: Vec<VisibilityTableRowSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilityTableSharedSpec {
    pub id: String,
    pub p1: String,
    pub p2: String,
    pub left_map: BTreeMap<String, Vec<String>>,
    pub right_map: BTreeMap<String, Vec<String>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VisibilityTableCandidateKind {
    Local {
        patch: String,
        map: BTreeMap<String, Vec<String>>,
    },
    Shared {
        p1: String,
        p2: String,
        left_map: BTreeMap<String, Vec<String>>,
        right_map: BTreeMap<String, Vec<String>>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilityTableCandidateSpec {
    pub id: String,
    pub cost: Option<Rat>,
    pub origin: Provenance,
    pub kind: VisibilityTableCandidateKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilityTableSpec {
    pub coords: Vec<String>,
    pub patches: Vec<VisibilityTablePatchSpec>,
    pub supports: Vec<VisibilitySupportSpec>,
    pub shared_readouts: Vec<VisibilityTableSharedSpec>,
    pub candidates: Vec<VisibilityTableCandidateSpec>,
}

// ---- 2. アフィン変更族モード ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilityAffinePatchSpec {
    pub id: String,
    pub coords: Vec<String>,
    pub base_point: Vec<ScalarLit>,
    pub direction_matrix: Vec<Vec<ScalarLit>>,
    pub eval_matrix: Vec<Vec<ScalarLit>>,
    pub eval_offset: Vec<ScalarLit>,
    pub pub_matrix: Vec<Vec<ScalarLit>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilityAffineSharedSpec {
    pub id: String,
    pub p1: String,
    pub p2: String,
    pub on_coords: Vec<String>,
    pub matrix: Vec<Vec<ScalarLit>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VisibilityAffineCandidateKind {
    Local {
        patch: String,
        matrix: Vec<Vec<ScalarLit>>,
    },
    Shared {
        p1: String,
        p2: String,
        on_coords: Vec<String>,
        matrix: Vec<Vec<ScalarLit>>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilityAffineCandidateSpec {
    pub id: String,
    pub cost: Option<Rat>,
    pub origin: Provenance,
    pub kind: VisibilityAffineCandidateKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilityAffineSpec {
    pub coords: Vec<String>,
    pub patches: Vec<VisibilityAffinePatchSpec>,
    pub supports: Vec<VisibilitySupportSpec>,
    pub shared_readouts: Vec<VisibilityAffineSharedSpec>,
    pub candidates: Vec<VisibilityAffineCandidateSpec>,
}

// ---- 統合タスク & 検証済みラッパー ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilityTaskSpec {
    pub name: String,
    pub coeff_domain: CoeffDomain,
    pub provenance: Provenance,
    pub nonlinear_out_of_scope: bool,
    pub unobserved_slots: Vec<String>,
    pub finite_table: Option<VisibilityTableSpec>,
    pub affine: Option<VisibilityAffineSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedVisibilityTask {
    spec: VisibilityTaskSpec,
}

impl CheckedVisibilityTask {
    pub fn header(&self) -> TaskHeader {
        TaskHeader {
            name: self.spec.name.clone(),
            coeff_domain: Some(self.spec.coeff_domain.clone()),
            provenance: self.spec.provenance.clone(),
        }
    }

    pub fn spec(&self) -> &VisibilityTaskSpec {
        &self.spec
    }

    pub fn name(&self) -> &str {
        &self.spec.name
    }

    pub fn coeff_domain(&self) -> &CoeffDomain {
        &self.spec.coeff_domain
    }

    pub fn provenance(&self) -> &Provenance {
        &self.spec.provenance
    }

    pub fn unobserved_slots(&self) -> &[String] {
        &self.spec.unobserved_slots
    }

    pub fn finite_table(&self) -> Option<&VisibilityTableSpec> {
        self.spec.finite_table.as_ref()
    }

    pub fn affine(&self) -> Option<&VisibilityAffineSpec> {
        self.spec.affine.as_ref()
    }
}

fn conv_err(detail: impl Into<String>) -> ValidationError {
    ValidationError::ConversionError {
        detail: detail.into(),
    }
}

fn require_non_empty(s: &str, context: &str) -> Result<(), ValidationError> {
    if s.trim().is_empty() {
        Err(ValidationError::EmptyName {
            context: context.to_owned(),
        })
    } else {
        Ok(())
    }
}

fn validate_coords_and_patches(
    global_coords: &[String],
    patches: &[(&str, &[String])],
    context: &str,
) -> Result<HashMap<String, HashSet<String>>, ValidationError> {
    if global_coords.is_empty() {
        return Err(conv_err(format!("{context}: coords must be non-empty")));
    }
    let mut global_set = HashSet::new();
    for c in global_coords {
        require_non_empty(c, &format!("{context}.coord"))?;
        if !global_set.insert(c.as_str()) {
            return Err(ValidationError::DuplicateDecl {
                kind: "visibility_coord",
                name: c.clone(),
            });
        }
    }
    if patches.is_empty() {
        return Err(conv_err(format!("{context}: patches must be non-empty")));
    }
    let mut patch_map: HashMap<String, HashSet<String>> = HashMap::new();
    let mut covered = HashSet::new();
    for &(pid, pcoords) in patches {
        require_non_empty(pid, &format!("{context}.patch"))?;
        if patch_map.contains_key(pid) {
            return Err(ValidationError::DuplicateDecl {
                kind: "visibility_patch",
                name: pid.to_owned(),
            });
        }
        if pcoords.is_empty() {
            return Err(conv_err(format!(
                "{context}: patch `{pid}` must list non-empty coords"
            )));
        }
        let mut pset = HashSet::new();
        for c in pcoords {
            if !global_set.contains(c.as_str()) {
                return Err(ValidationError::UnknownRef {
                    kind: "visibility_coord",
                    name: c.clone(),
                    context: format!("{context}.patch `{pid}`"),
                });
            }
            if !pset.insert(c.clone()) {
                return Err(ValidationError::DuplicateDecl {
                    kind: "visibility_patch_coord",
                    name: format!("{pid}.{c}"),
                });
            }
            covered.insert(c.as_str());
        }
        patch_map.insert(pid.to_owned(), pset);
    }
    if covered.len() != global_set.len() {
        return Err(conv_err(format!(
            "{context}: patches do not cover all global coords (Construction 20.21)"
        )));
    }
    Ok(patch_map)
}

fn validate_supports(
    supports: &[VisibilitySupportSpec],
    patch_coords: &HashMap<String, HashSet<String>>,
    context: &str,
) -> Result<(), ValidationError> {
    let mut seen = HashSet::new();
    for s in supports {
        require_non_empty(&s.id, &format!("{context}.support"))?;
        let key = (s.kind as u8, s.id.clone());
        if !seen.insert(key) {
            return Err(ValidationError::DuplicateDecl {
                kind: "visibility_support",
                name: s.id.clone(),
            });
        }
        let Some(pset) = patch_coords.get(&s.patch) else {
            return Err(ValidationError::UnknownRef {
                kind: "visibility_patch",
                name: s.patch.clone(),
                context: format!("{context}.support `{}`", s.id),
            });
        };
        for c in &s.support {
            if !pset.contains(c) {
                return Err(conv_err(format!(
                    "{context}: support `{}` coord `{c}` escapes patch `{}` (Construction 20.21)",
                    s.id, s.patch
                )));
            }
        }
    }
    Ok(())
}

fn validate_candidate_costs_and_origins<'a>(
    cands: impl Iterator<Item = (&'a str, Option<&'a Rat>, &'a Provenance)>,
    context: &str,
) -> Result<(), ValidationError> {
    let mut any_cost = false;
    let mut all_cost = true;
    let mut seen = HashSet::new();
    for (id, cost, origin) in cands {
        require_non_empty(id, &format!("{context}.candidate"))?;
        if !seen.insert(id) {
            return Err(ValidationError::DuplicateDecl {
                kind: "visibility_candidate",
                name: id.to_owned(),
            });
        }
        validate_nonempty_provenance(origin, &format!("{context}.candidate `{id}`"))?;
        match cost {
            Some(c) => {
                any_cost = true;
                if c < &Rat::zero() {
                    return Err(conv_err(format!(
                        "{context}: candidate `{id}` cost `{c}` must be non-negative"
                    )));
                }
            }
            None => all_cost = false,
        }
    }
    if any_cost && !all_cost {
        return Err(conv_err(format!(
            "{context}: candidate costs must be either all specified or all omitted"
        )));
    }
    Ok(())
}

fn validate_table_row_map(
    patch: &str,
    map: &BTreeMap<String, Vec<String>>,
    patch_rows: &BTreeMap<&str, &BTreeMap<&str, &[String]>>,
    context: &str,
) -> Result<(), ValidationError> {
    let Some(rows) = patch_rows.get(patch) else {
        return Err(ValidationError::UnknownRef {
            kind: "visibility_patch",
            name: patch.to_owned(),
            context: context.to_owned(),
        });
    };
    if map.len() != rows.len() {
        return Err(conv_err(format!(
            "{context}: row map for patch `{patch}` covers {} rows, expected {}",
            map.len(),
            rows.len()
        )));
    }
    let mut expected_arity: Option<usize> = None;
    for (rid, out_vals) in map {
        if !rows.contains_key(rid.as_str()) {
            return Err(ValidationError::UnknownRef {
                kind: "visibility_table_row",
                name: rid.clone(),
                context: context.to_owned(),
            });
        }
        if let Some(a) = expected_arity {
            if out_vals.len() != a {
                return Err(conv_err(format!(
                    "{context}: row `{rid}` output arity {} != {a}",
                    out_vals.len()
                )));
            }
        } else {
            expected_arity = Some(out_vals.len());
        }
    }
    Ok(())
}

fn validate_table_shared_pair(
    p1: &str,
    p2: &str,
    left_map: &BTreeMap<String, Vec<String>>,
    right_map: &BTreeMap<String, Vec<String>>,
    patch_coord_order: &HashMap<&str, &[String]>,
    patch_rows: &BTreeMap<&str, &BTreeMap<&str, &[String]>>,
    context: &str,
) -> Result<(), ValidationError> {
    if p1 == p2 {
        return Err(conv_err(format!("{context}: requires distinct patches")));
    }
    validate_table_row_map(p1, left_map, patch_rows, &format!("{context}.left"))?;
    validate_table_row_map(p2, right_map, patch_rows, &format!("{context}.right"))?;
    let c1 = patch_coord_order[p1];
    let c2 = patch_coord_order[p2];
    let shared: Vec<&str> = c1
        .iter()
        .filter(|x| c2.iter().any(|y| y == *x))
        .map(String::as_str)
        .collect();
    let idx1: Vec<usize> = shared
        .iter()
        .map(|s| c1.iter().position(|c| c == s).unwrap())
        .collect();
    let idx2: Vec<usize> = shared
        .iter()
        .map(|s| c2.iter().position(|c| c == s).unwrap())
        .collect();

    let rows1 = patch_rows[p1];
    let rows2 = patch_rows[p2];
    let mut seen: BTreeMap<Vec<String>, (&str, &[String])> = BTreeMap::new();
    for (rid, vals) in rows1 {
        let proj: Vec<String> = idx1.iter().map(|&i| vals[i].clone()).collect();
        let out = left_map[*rid].as_slice();
        if let Some((prev_id, prev_out)) = seen.get(&proj) {
            if *prev_out != out {
                return Err(conv_err(format!(
                    "{context}: left `{p1}` rows `{prev_id}` and `{rid}` differ on overlap"
                )));
            }
        } else {
            seen.insert(proj, (*rid, out));
        }
    }
    let mut right_seen: BTreeMap<Vec<String>, (&str, &[String])> = BTreeMap::new();
    for (rid, vals) in rows2 {
        let proj: Vec<String> = idx2.iter().map(|&i| vals[i].clone()).collect();
        let out = right_map[*rid].as_slice();
        if let Some((prev_id, prev_out)) = right_seen.get(&proj)
            && *prev_out != out
        {
            return Err(conv_err(format!(
                "{context}: right `{p2}` rows `{prev_id}` and `{rid}` differ on overlap"
            )));
        }
        if let Some((l_id, l_out)) = seen.get(&proj)
            && *l_out != out
        {
            return Err(conv_err(format!(
                "{context}: left `{l_id}` and right `{rid}` disagree on overlap"
            )));
        }
        right_seen.insert(proj, (*rid, out));
    }
    Ok(())
}

fn validate_finite_table(ft: &VisibilityTableSpec, context: &str) -> Result<(), ValidationError> {
    let patch_pairs: Vec<(&str, &[String])> = ft
        .patches
        .iter()
        .map(|p| (p.id.as_str(), p.coords.as_slice()))
        .collect();
    let patch_coords = validate_coords_and_patches(&ft.coords, &patch_pairs, context)?;
    validate_supports(&ft.supports, &patch_coords, context)?;

    let mut patch_coord_order: HashMap<&str, &[String]> = HashMap::new();
    let mut owned_rows: Vec<(&str, BTreeMap<&str, &[String]>)> =
        Vec::with_capacity(ft.patches.len());
    for p in &ft.patches {
        patch_coord_order.insert(&p.id, &p.coords);
        if p.rows.is_empty() {
            return Err(conv_err(format!(
                "{context}: patch `{}` must contain at least one row",
                p.id
            )));
        }
        let mut rmap = HashMap::new();
        let mut eval_arity: Option<usize> = None;
        let mut pub_arity: Option<usize> = None;
        for row in &p.rows {
            require_non_empty(&row.id, &format!("{context}.patch `{}`.row", p.id))?;
            if rmap.contains_key(row.id.as_str()) {
                return Err(ValidationError::DuplicateDecl {
                    kind: "visibility_table_row",
                    name: row.id.clone(),
                });
            }
            if row.values.len() != p.coords.len() {
                return Err(conv_err(format!(
                    "{context}: row `{}` values len {} != coords len {}",
                    row.id,
                    row.values.len(),
                    p.coords.len()
                )));
            }
            if let Some(a) = eval_arity {
                if row.eval.len() != a {
                    return Err(conv_err(format!("{context}: inconsistent eval arity")));
                }
            } else {
                eval_arity = Some(row.eval.len());
            }
            if let Some(a) = pub_arity {
                if row.pub_vals.len() != a {
                    return Err(conv_err(format!("{context}: inconsistent pub_vals arity")));
                }
            } else {
                pub_arity = Some(row.pub_vals.len());
            }
            rmap.insert(row.id.as_str(), row.eval.as_slice());
        }
        // 座標値投影用に values スライスを保持したマップを別に構築する。
        let _ = rmap;
        owned_rows.push((
            &p.id,
            p.rows
                .iter()
                .map(|r| (r.id.as_str(), r.values.as_slice()))
                .collect(),
        ));
    }
    let patch_rows: BTreeMap<&str, &BTreeMap<&str, &[String]>> =
        owned_rows.iter().map(|(id, m)| (*id, m)).collect();

    let mut seen_shared = HashSet::new();
    for sr in &ft.shared_readouts {
        require_non_empty(&sr.id, &format!("{context}.shared_readout"))?;
        if !seen_shared.insert(sr.id.as_str()) {
            return Err(ValidationError::DuplicateDecl {
                kind: "visibility_shared_readout",
                name: sr.id.clone(),
            });
        }
        validate_table_shared_pair(
            &sr.p1,
            &sr.p2,
            &sr.left_map,
            &sr.right_map,
            &patch_coord_order,
            &patch_rows,
            &format!("{context}.shared_readout `{}`", sr.id),
        )?;
    }

    validate_candidate_costs_and_origins(
        ft.candidates
            .iter()
            .map(|c| (c.id.as_str(), c.cost.as_ref(), &c.origin)),
        context,
    )?;
    for cand in &ft.candidates {
        let c_ctx = format!("{context}.candidate `{}`", cand.id);
        match &cand.kind {
            VisibilityTableCandidateKind::Local { patch, map } => {
                validate_table_row_map(patch, map, &patch_rows, &c_ctx)?;
            }
            VisibilityTableCandidateKind::Shared {
                p1,
                p2,
                left_map,
                right_map,
            } => {
                validate_table_shared_pair(
                    p1,
                    p2,
                    left_map,
                    right_map,
                    &patch_coord_order,
                    &patch_rows,
                    &c_ctx,
                )?;
            }
        }
    }
    Ok(())
}

fn validate_scalar_domain(
    lit: &ScalarLit,
    expected: &CoeffDomain,
    context: &str,
) -> Result<(), ValidationError> {
    validate_scalar_lit(lit, expected, context)
}

fn validate_matrix_cols(
    mat: &[Vec<ScalarLit>],
    cols: usize,
    domain: &CoeffDomain,
    context: &str,
) -> Result<(), ValidationError> {
    for (r_i, row) in mat.iter().enumerate() {
        if row.len() != cols {
            return Err(conv_err(format!(
                "{context}: matrix row {r_i} has {} cols, expected {cols}",
                row.len()
            )));
        }
        for v in row {
            validate_scalar_domain(v, domain, context)?;
        }
    }
    Ok(())
}

fn validate_affine(
    af: &VisibilityAffineSpec,
    domain: &CoeffDomain,
    context: &str,
) -> Result<(), ValidationError> {
    let patch_pairs: Vec<(&str, &[String])> = af
        .patches
        .iter()
        .map(|p| (p.id.as_str(), p.coords.as_slice()))
        .collect();
    let patch_coords = validate_coords_and_patches(&af.coords, &patch_pairs, context)?;
    validate_supports(&af.supports, &patch_coords, context)?;

    for p in &af.patches {
        let n_i = p.coords.len();
        let p_ctx = format!("{context}.patch `{}`", p.id);
        if p.base_point.len() != n_i {
            return Err(conv_err(format!(
                "{p_ctx}: base_point len {} != {n_i}",
                p.base_point.len()
            )));
        }
        for v in &p.base_point {
            validate_scalar_domain(v, domain, &p_ctx)?;
        }
        if p.direction_matrix.len() != n_i {
            return Err(conv_err(format!(
                "{p_ctx}: direction_matrix rows {} != {n_i}",
                p.direction_matrix.len()
            )));
        }
        if n_i > 0 {
            let m_i = p.direction_matrix[0].len();
            validate_matrix_cols(
                &p.direction_matrix,
                m_i,
                domain,
                &format!("{p_ctx}.direction_matrix"),
            )?;
        }
        if p.eval_matrix.len() != p.eval_offset.len() {
            return Err(conv_err(format!(
                "{p_ctx}: eval_matrix rows != eval_offset len"
            )));
        }
        validate_matrix_cols(&p.eval_matrix, n_i, domain, &format!("{p_ctx}.eval_matrix"))?;
        for v in &p.eval_offset {
            validate_scalar_domain(v, domain, &format!("{p_ctx}.eval_offset"))?;
        }
        validate_matrix_cols(&p.pub_matrix, n_i, domain, &format!("{p_ctx}.pub_matrix"))?;
    }

    let check_on_coords = |p1: &str, p2: &str, on_coords: &[String], ctx: &str| {
        if p1 == p2 {
            return Err(conv_err(format!("{ctx}: requires distinct patches")));
        }
        let Some(s1) = patch_coords.get(p1) else {
            return Err(ValidationError::UnknownRef {
                kind: "visibility_patch",
                name: p1.to_owned(),
                context: ctx.to_owned(),
            });
        };
        let Some(s2) = patch_coords.get(p2) else {
            return Err(ValidationError::UnknownRef {
                kind: "visibility_patch",
                name: p2.to_owned(),
                context: ctx.to_owned(),
            });
        };
        if on_coords.is_empty() {
            return Err(conv_err(format!("{ctx}: requires non-empty on_coords")));
        }
        let mut seen_on = HashSet::new();
        for c in on_coords {
            if !seen_on.insert(c.as_str()) {
                return Err(ValidationError::DuplicateDecl {
                    kind: "visibility_shared_coord",
                    name: c.clone(),
                });
            }
            if !s1.contains(c) || !s2.contains(c) {
                return Err(conv_err(format!(
                    "{ctx}: coord `{c}` not shared by `{p1}` and `{p2}`"
                )));
            }
        }
        Ok(())
    };

    let mut seen_shared = HashSet::new();
    for sr in &af.shared_readouts {
        require_non_empty(&sr.id, &format!("{context}.shared_readout"))?;
        if !seen_shared.insert(sr.id.as_str()) {
            return Err(ValidationError::DuplicateDecl {
                kind: "visibility_shared_readout",
                name: sr.id.clone(),
            });
        }
        let sr_ctx = format!("{context}.shared_readout `{}`", sr.id);
        check_on_coords(&sr.p1, &sr.p2, &sr.on_coords, &sr_ctx)?;
        validate_matrix_cols(&sr.matrix, sr.on_coords.len(), domain, &sr_ctx)?;
    }

    validate_candidate_costs_and_origins(
        af.candidates
            .iter()
            .map(|c| (c.id.as_str(), c.cost.as_ref(), &c.origin)),
        context,
    )?;
    for cand in &af.candidates {
        let c_ctx = format!("{context}.candidate `{}`", cand.id);
        match &cand.kind {
            VisibilityAffineCandidateKind::Local { patch, matrix } => {
                let Some(pset) = patch_coords.get(patch) else {
                    return Err(ValidationError::UnknownRef {
                        kind: "visibility_patch",
                        name: patch.clone(),
                        context: c_ctx,
                    });
                };
                validate_matrix_cols(matrix, pset.len(), domain, &c_ctx)?;
            }
            VisibilityAffineCandidateKind::Shared {
                p1,
                p2,
                on_coords,
                matrix,
            } => {
                check_on_coords(p1, p2, on_coords, &c_ctx)?;
                validate_matrix_cols(matrix, on_coords.len(), domain, &c_ctx)?;
            }
        }
    }
    let _ = Signed::is_negative(&BigInt::zero());
    Ok(())
}

pub fn validate_visibility_task(
    spec: VisibilityTaskSpec,
) -> Result<CheckedVisibilityTask, ValidationError> {
    let _vctx = ValidationCtx::begin(
        "visibility",
        &spec.name,
        Some(&spec.coeff_domain),
        &spec.provenance,
        ProvenancePolicy::RequireNonEmpty,
    )?;
    let ctx = format!("visibility `{}`", spec.name);
    match (&spec.finite_table, &spec.affine) {
        (Some(ft), None) => validate_finite_table(ft, &format!("{ctx}.finite_table"))?,
        (None, Some(af)) => validate_affine(af, &spec.coeff_domain, &format!("{ctx}.affine"))?,
        (None, None) if spec.nonlinear_out_of_scope || !spec.unobserved_slots.is_empty() => {}
        _ => {
            return Err(conv_err(format!(
                "{ctx}: must specify `finite_table`, `affine`, or `nonlinear_out_of_scope`"
            )));
        }
    }
    Ok(CheckedVisibilityTask { spec })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::sample_prov;
    use num_bigint::BigInt;

    #[test]
    fn visibility_affine_rejects_unreduced_rational() {
        let prov = sample_prov();
        let mk_spec = |num: i64, den: i64| VisibilityTaskSpec {
            name: "vis_unreduced_q".to_owned(),
            coeff_domain: CoeffDomain::Q,
            provenance: prov.clone(),
            nonlinear_out_of_scope: false,
            unobserved_slots: Vec::new(),
            finite_table: None,
            affine: Some(VisibilityAffineSpec {
                coords: vec!["x".to_owned()],
                patches: vec![VisibilityAffinePatchSpec {
                    id: "p0".to_owned(),
                    coords: vec!["x".to_owned()],
                    base_point: vec![ScalarLit::Q {
                        num: BigInt::from(num),
                        den: BigInt::from(den),
                    }],
                    direction_matrix: vec![vec![ScalarLit::Q {
                        num: BigInt::from(1),
                        den: BigInt::from(1),
                    }]],
                    eval_matrix: vec![vec![ScalarLit::Q {
                        num: BigInt::from(1),
                        den: BigInt::from(1),
                    }]],
                    eval_offset: vec![ScalarLit::Q {
                        num: BigInt::from(0),
                        den: BigInt::from(1),
                    }],
                    pub_matrix: vec![vec![ScalarLit::Q {
                        num: BigInt::from(1),
                        den: BigInt::from(1),
                    }]],
                }],
                supports: Vec::new(),
                shared_readouts: Vec::new(),
                candidates: Vec::new(),
            }),
        };
        assert!(matches!(
            validate_visibility_task(mk_spec(2, 4)),
            Err(ValidationError::InvalidRational { .. })
        ));
        assert!(matches!(
            validate_visibility_task(mk_spec(0, 2)),
            Err(ValidationError::InvalidRational { .. })
        ));
        assert!(validate_visibility_task(mk_spec(1, 2)).is_ok());
    }
}
