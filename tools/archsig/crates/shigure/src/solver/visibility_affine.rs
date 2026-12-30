//! AAT 第20章後半（§20.9–20.11）アフィン変更族ソルバー（$\mathbb{Q} / \mathbb{F}_p / \mathbb{Z}$ 統一ループ）。

use super::visibility_affine_field::FieldBackend;
use super::visibility_affine_z::ZBackend;
use crate::algebra::hitting_set::{
    HittingSetInput, HittingSetOutcome, enumerate_minimal_hitting_sets,
};
use crate::algebra::matrix::{mat_mul_bounded, mat_vec_bounded};
use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
use crate::ir::provenance::MathClause;
use crate::ir::result::visibility::{
    FalseMatchCounterexample, ImageFactorizationSummary, PatchVisibilityResult,
    UnresolvedVisibilityCounterexample, VisibilityCounterexample, VisibilityOutcomeDetail,
    WeightedCompletionEntry,
};
use crate::ir::result::{ApplicabilityCheck, ReevalCheck, SilenceReason};
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::ir::visibility::{
    VisibilityAffineCandidateKind, VisibilityAffineCandidateSpec, VisibilityAffinePatchSpec,
    VisibilityAffineSpec,
};
use crate::limits::ShigureLimitsExt;
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, HashMap};
use std::fmt;

pub(super) type LocalAffineSolution<C> = (Vec<C>, Vec<Vec<C>>);
pub(super) type OverlapEntry = (usize, usize, usize, usize, String);

pub(super) struct AffineLayout<'a> {
    pub patch_pos: &'a HashMap<&'a str, usize>,
    pub offsets: &'a [usize],
    pub total_x: usize,
    pub overlaps: &'a [OverlapEntry],
}

pub(super) trait AffineScalar: RingCoeff + fmt::Display {
    fn from_lit(lit: &ScalarLit, zero: &Self) -> Self;
}

impl AffineScalar for Rat {
    fn from_lit(lit: &ScalarLit, _zero: &Self) -> Self {
        match lit {
            ScalarLit::Q { num, den } => {
                Rat::new(num.clone(), den.clone()).expect("validated Q literal")
            }
            _ => unreachable!("domain validated as Q"),
        }
    }
}

impl AffineScalar for FpElem {
    fn from_lit(lit: &ScalarLit, zero: &Self) -> Self {
        match lit {
            ScalarLit::Fp { value, .. } => {
                FpElem::from_checked_prime(BigInt::from(value.clone()), zero.modulus().clone())
            }
            _ => unreachable!("domain validated as Fp"),
        }
    }
}

impl AffineScalar for BigInt {
    fn from_lit(lit: &ScalarLit, _zero: &Self) -> Self {
        match lit {
            ScalarLit::Z(n) => n.clone(),
            _ => unreachable!("domain validated as Z"),
        }
    }
}

pub(super) fn vec_from_lit<C: AffineScalar>(v: &[ScalarLit], zero: &C) -> Vec<C> {
    v.iter().map(|l| C::from_lit(l, zero)).collect()
}

pub(super) fn mat_from_lit<C: AffineScalar>(m: &[Vec<ScalarLit>], zero: &C) -> Vec<Vec<C>> {
    m.iter().map(|r| vec_from_lit(r, zero)).collect()
}

pub(super) use crate::algebra::matrix::{mat_mul, mat_vec};

pub(super) fn verify_local_laws_on_x<C: AffineScalar>(
    af: &VisibilityAffineSpec,
    offsets: &[usize],
    x_vec: &[C],
    zero: &C,
) -> bool {
    for (p_idx, p) in af.patches.iter().enumerate() {
        let x_p = &x_vec[offsets[p_idx]..offsets[p_idx] + p.coords.len()];
        let l_mat = mat_from_lit(&p.eval_matrix, zero);
        let c_vec = vec_from_lit(&p.eval_offset, zero);
        if mat_vec(&l_mat, x_p, zero) != c_vec {
            return false;
        }
    }
    true
}

fn expand_shared_rows_for_patch<C: AffineScalar>(
    patch: &VisibilityAffinePatchSpec,
    on_coords: &[String],
    matrix: &[Vec<ScalarLit>],
    zero: &C,
) -> Vec<Vec<C>> {
    let n_i = patch.coords.len();
    let col_map: Vec<usize> = on_coords
        .iter()
        .map(|c| patch.coords.iter().position(|pc| pc == c).unwrap())
        .collect();
    matrix
        .iter()
        .map(|raw_row| {
            let mut out = vec![zero.zero_like(); n_i];
            for (j, lit) in raw_row.iter().enumerate() {
                out[col_map[j]] = C::from_lit(lit, zero);
            }
            out
        })
        .collect()
}

fn build_patch_r_mat<C: AffineScalar>(
    af: &VisibilityAffineSpec,
    patch_idx: usize,
    active: &[bool],
    zero: &C,
) -> Vec<Vec<C>> {
    let patch = &af.patches[patch_idx];
    let mut r_mat = mat_from_lit(&patch.pub_matrix, zero);
    for sr in &af.shared_readouts {
        if sr.p1 == patch.id || sr.p2 == patch.id {
            r_mat.extend(expand_shared_rows_for_patch(
                patch,
                &sr.on_coords,
                &sr.matrix,
                zero,
            ));
        }
    }
    for (c_idx, cand) in af.candidates.iter().enumerate() {
        if !active[c_idx] {
            continue;
        }
        match &cand.kind {
            VisibilityAffineCandidateKind::Local { patch: cp, matrix } if cp == &patch.id => {
                r_mat.extend(mat_from_lit(matrix, zero));
            }
            VisibilityAffineCandidateKind::Shared {
                p1,
                p2,
                on_coords,
                matrix,
            } if p1 == &patch.id || p2 == &patch.id => {
                r_mat.extend(expand_shared_rows_for_patch(patch, on_coords, matrix, zero));
            }
            _ => {}
        }
    }
    r_mat
}

fn candidate_patch_r_mat<C: AffineScalar>(
    patch: &VisibilityAffinePatchSpec,
    cand: &VisibilityAffineCandidateSpec,
    zero: &C,
) -> Option<Vec<Vec<C>>> {
    match &cand.kind {
        VisibilityAffineCandidateKind::Local { patch: cp, matrix } if cp == &patch.id => {
            Some(mat_from_lit(matrix, zero))
        }
        VisibilityAffineCandidateKind::Shared {
            p1,
            p2,
            on_coords,
            matrix,
        } if p1 == &patch.id || p2 == &patch.id => {
            Some(expand_shared_rows_for_patch(patch, on_coords, matrix, zero))
        }
        _ => None,
    }
}

fn build_overlaps_and_h<C: AffineScalar>(
    af: &VisibilityAffineSpec,
    zero: &C,
) -> (Vec<usize>, Vec<OverlapEntry>, Vec<Vec<C>>) {
    let mut offsets = Vec::with_capacity(af.patches.len());
    let mut cur = 0usize;
    for p in &af.patches {
        offsets.push(cur);
        cur += p.coords.len();
    }
    let total_x = cur;
    let one = zero.one_like();
    let neg_one = one.neg_ref();
    let mut overlaps = Vec::new();
    let mut h_mat = Vec::new();
    for i in 0..af.patches.len() {
        for j in (i + 1)..af.patches.len() {
            for (ci, c) in af.patches[i].coords.iter().enumerate() {
                if let Some(cj) = af.patches[j].coords.iter().position(|x| x == c) {
                    overlaps.push((i, ci, j, cj, c.clone()));
                    let mut row = vec![zero.zero_like(); total_x];
                    row[offsets[i] + ci] = one.clone();
                    row[offsets[j] + cj] = neg_one.clone();
                    h_mat.push(row);
                }
            }
        }
    }
    (offsets, overlaps, h_mat)
}

fn append_shared_diff_rows<C: AffineScalar>(
    af: &VisibilityAffineSpec,
    layout: &AffineLayout<'_>,
    shared_pair: (&str, &str, &[String], &[Vec<ScalarLit>]),
    zero: &C,
    out: &mut Vec<Vec<C>>,
) {
    let (p1, p2, on_coords, matrix) = shared_pair;
    let i = layout.patch_pos[p1];
    let j = layout.patch_pos[p2];
    let pos1: Vec<usize> = on_coords
        .iter()
        .map(|c| layout.offsets[i] + af.patches[i].coords.iter().position(|pc| pc == c).unwrap())
        .collect();
    let pos2: Vec<usize> = on_coords
        .iter()
        .map(|c| layout.offsets[j] + af.patches[j].coords.iter().position(|pc| pc == c).unwrap())
        .collect();
    for raw_row in matrix {
        let mut row = vec![zero.zero_like(); layout.total_x];
        for (k, lit) in raw_row.iter().enumerate() {
            let val = C::from_lit(lit, zero);
            row[pos1[k]] = row[pos1[k]].add_ref(&val);
            row[pos2[k]] = row[pos2[k]].sub_ref(&val);
        }
        out.push(row);
    }
}

fn build_s_matrix<C: AffineScalar>(
    af: &VisibilityAffineSpec,
    layout: &AffineLayout<'_>,
    active: &[bool],
    zero: &C,
) -> Vec<Vec<C>> {
    let mut s_mat = Vec::new();
    for sr in &af.shared_readouts {
        append_shared_diff_rows(
            af,
            layout,
            (&sr.p1, &sr.p2, &sr.on_coords, &sr.matrix),
            zero,
            &mut s_mat,
        );
    }
    for (c_idx, cand) in af.candidates.iter().enumerate() {
        if !active[c_idx] {
            continue;
        }
        if let VisibilityAffineCandidateKind::Shared {
            p1,
            p2,
            on_coords,
            matrix,
        } = &cand.kind
        {
            append_shared_diff_rows(af, layout, (p1, p2, on_coords, matrix), zero, &mut s_mat);
        }
    }
    s_mat
}

pub(super) fn map_algebra_err(err: AlgebraError) -> SilenceReason {
    SilenceReason::from_algebra_with(err, |other| SilenceReason::FiniteEnumerationOutOfScope {
        detail: other.to_string(),
    })
}

/// 周囲線形写像 `m_rows` と基準点読み出し `r_x0`・評価値 `l_x0_minus_c` から、
/// オフセット文字列ベクトルおよび `M*y + offset` 形式の式行を構築する。
pub(super) fn build_linear_formula_rows<C: AffineScalar>(
    m_rows: &[Vec<C>],
    r_x0: &[C],
    l_x0_minus_c: &[C],
    zero: &C,
) -> (Vec<String>, Vec<String>) {
    let m_rx0 = mat_vec(m_rows, r_x0, zero);
    let offset_c: Vec<C> = l_x0_minus_c
        .iter()
        .zip(&m_rx0)
        .map(|(a, b)| a.sub_ref(b))
        .collect();
    let offset_str: Vec<String> = offset_c.iter().map(ToString::to_string).collect();
    let mut formula_rows = Vec::with_capacity(m_rows.len());
    for (r_idx, row) in m_rows.iter().enumerate() {
        let terms: Vec<String> = row
            .iter()
            .enumerate()
            .filter(|(_, v)| !v.coeff_is_zero())
            .map(|(j, v)| format!("{v}*y[{j}]"))
            .collect();
        let mut expr = if terms.is_empty() {
            "0".to_owned()
        } else {
            terms.join(" + ")
        };
        if !offset_c[r_idx].coeff_is_zero() {
            expr = format!("{expr} + {}", offset_str[r_idx]);
        }
        formula_rows.push(expr);
    }
    (offset_str, formula_rows)
}

pub(super) fn format_matrix_strings<C: AffineScalar>(m: &[Vec<C>]) -> Vec<Vec<String>> {
    m.iter()
        .map(|r| r.iter().map(ToString::to_string).collect())
        .collect()
}

pub(super) struct PatchImageInputs<'a, C: AffineScalar> {
    pub patch_id: &'a str,
    pub p_mat: &'a [Vec<C>],
    pub e_mat: &'a [Vec<C>],
    pub r_x0: &'a [C],
    pub l_x0_minus_c: &'a [C],
    pub m_i: usize,
    pub d_i: usize,
    pub zero: &'a C,
}

/// 係数環（体 $\mathbb{Q}/\mathbb{F}_p$ vs 整数 $\mathbb{Z}$）ごとの線形代数プリミティブ境界。
pub(super) trait AffineBackend<C: AffineScalar> {
    type PreparedPatch;

    /// 周囲 $\mathbb{Z}$ 延長フラグの表現（体は `None`、整数環は `Some(holds)`）。
    fn ambient_z_flag(&self, holds: bool) -> Option<bool>;

    /// 線形系 `mat * s = rhs` を解き、解が存在すれば `(particular, kernel_basis)` を返す。
    fn solve_linear_system(
        &self,
        mat: &[Vec<C>],
        num_cols: usize,
        rhs: &[C],
        zero: &C,
        ctx: &str,
    ) -> Result<Option<LocalAffineSolution<C>>, SilenceReason>;

    /// パッチ可視性判定に向けて `P = R * A` の核基底および分解データを準備する。
    fn prepare_patch_image(
        &self,
        patch_id: &str,
        p_mat: &[Vec<C>],
        m_i: usize,
        zero: &C,
    ) -> Result<Self::PreparedPatch, SilenceReason>;

    /// 準備済み分解から `ker(P)` の基底を返す。
    fn kernel_basis<'a>(&self, prepared: &'a Self::PreparedPatch) -> &'a [Vec<C>];

    /// `ker(P) ⊆ ker(E)` 成立時の実像因子化と周囲 $\mathbb{Z}$ 延長可否を構築する。
    fn build_image_factorization(
        &self,
        prepared: &Self::PreparedPatch,
        inputs: &PatchImageInputs<'_, C>,
    ) -> Result<(Option<bool>, ImageFactorizationSummary), SilenceReason>;

    fn eval_patch_visibility(
        &self,
        patch: &VisibilityAffinePatchSpec,
        r_mat: &[Vec<C>],
        local_solution_empty: bool,
        zero: &C,
    ) -> Result<(PatchVisibilityResult, Option<Vec<C>>), SilenceReason> {
        let x0 = vec_from_lit(&patch.base_point, zero);
        let a_mat = mat_from_lit(&patch.direction_matrix, zero);
        let l_mat = mat_from_lit(&patch.eval_matrix, zero);
        let c_vec = vec_from_lit(&patch.eval_offset, zero);
        let m_i = a_mat.first().map_or(0, Vec::len);

        let r_x0 = mat_vec(r_mat, &x0, zero);
        let l_x0_minus_c: Vec<C> = mat_vec(&l_mat, &x0, zero)
            .into_iter()
            .zip(&c_vec)
            .map(|(lx, c)| lx.sub_ref(c))
            .collect();

        if m_i == 0 {
            let zero_m = vec![vec![zero.zero_like(); r_mat.len()]; l_mat.len()];
            return Ok((
                PatchVisibilityResult {
                    patch_id: patch.id.clone(),
                    locally_visible: true,
                    ambient_z_extension_exists: self.ambient_z_flag(true),
                    image_factorization: Some(ImageFactorizationSummary {
                        ambient_linear: Some(format_matrix_strings(&zero_m)),
                        offset: l_x0_minus_c.iter().map(ToString::to_string).collect(),
                        formula_rows: l_x0_minus_c.iter().map(ToString::to_string).collect(),
                        table_map: None,
                        verified: true,
                    }),
                    visibility_counterexample: None,
                    local_solution_empty,
                },
                None,
            ));
        }

        let p_mat = mat_mul(r_mat, &a_mat, m_i, zero);
        let e_mat = mat_mul(&l_mat, &a_mat, m_i, zero);
        let prepared = self.prepare_patch_image(&patch.id, &p_mat, m_i, zero)?;

        for kv in self.kernel_basis(&prepared) {
            let ev = mat_vec(&e_mat, kv, zero);
            if ev.iter().any(|val| !val.coeff_is_zero()) {
                let diff = mat_vec(&a_mat, kv, zero);
                let x2: Vec<C> = x0.iter().zip(&diff).map(|(a, b)| a.add_ref(b)).collect();
                let r_x2 = mat_vec(r_mat, &x2, zero);
                let l_x2_minus_c: Vec<C> = mat_vec(&l_mat, &x2, zero)
                    .into_iter()
                    .zip(&c_vec)
                    .map(|(lx, c)| lx.sub_ref(c))
                    .collect();
                let verified = r_x0 == r_x2 && l_x0_minus_c != l_x2_minus_c;
                let cx = VisibilityCounterexample {
                    patch_id: patch.id.clone(),
                    first_label: "x0".to_owned(),
                    first_point: x0.iter().map(ToString::to_string).collect(),
                    second_label: "x0 + A*t".to_owned(),
                    second_point: x2.iter().map(ToString::to_string).collect(),
                    shared_readout_values: r_x0.iter().map(ToString::to_string).collect(),
                    first_eval: l_x0_minus_c.iter().map(ToString::to_string).collect(),
                    second_eval: l_x2_minus_c.iter().map(ToString::to_string).collect(),
                    verified,
                };
                return Ok((
                    PatchVisibilityResult {
                        patch_id: patch.id.clone(),
                        locally_visible: false,
                        ambient_z_extension_exists: self.ambient_z_flag(false),
                        image_factorization: None,
                        visibility_counterexample: Some(cx),
                        local_solution_empty,
                    },
                    Some(diff),
                ));
            }
        }

        let (ambient_z_extension_exists, image_factorization) = self.build_image_factorization(
            &prepared,
            &PatchImageInputs {
                patch_id: &patch.id,
                p_mat: &p_mat,
                e_mat: &e_mat,
                r_x0: &r_x0,
                l_x0_minus_c: &l_x0_minus_c,
                m_i,
                d_i: r_mat.len(),
                zero,
            },
        )?;

        Ok((
            PatchVisibilityResult {
                patch_id: patch.id.clone(),
                locally_visible: true,
                ambient_z_extension_exists,
                image_factorization: Some(image_factorization),
                visibility_counterexample: None,
                local_solution_empty,
            },
            None,
        ))
    }

    fn solve_patch_local(
        &self,
        patch: &VisibilityAffinePatchSpec,
        zero: &C,
    ) -> Result<Option<LocalAffineSolution<C>>, SilenceReason> {
        let x0 = vec_from_lit(&patch.base_point, zero);
        let a_mat = mat_from_lit(&patch.direction_matrix, zero);
        let l_mat = mat_from_lit(&patch.eval_matrix, zero);
        let c_vec = vec_from_lit(&patch.eval_offset, zero);
        let n_i = x0.len();
        let m_i = a_mat.first().map_or(0, Vec::len);
        let limits = crate::limits::active_limits();

        if l_mat.is_empty() {
            return Ok(Some((x0, a_mat)));
        }
        if m_i == 0 {
            let lx0 = mat_vec_bounded(&l_mat, &x0, zero, &limits, "visibility_local_m0")
                .map_err(map_algebra_err)?;
            return if lx0 == c_vec {
                Ok(Some((x0, vec![Vec::new(); n_i])))
            } else {
                Ok(None)
            };
        }

        let e_mat = mat_mul_bounded(&l_mat, &a_mat, m_i, zero, &limits, "visibility_local_e")
            .map_err(map_algebra_err)?;
        let lx0 = mat_vec_bounded(&l_mat, &x0, zero, &limits, "visibility_local_rhs")
            .map_err(map_algebra_err)?;
        let mut rhs = Vec::with_capacity(c_vec.len());
        for (c, lx) in c_vec.iter().zip(lx0) {
            let val = c.sub_ref(&lx);
            limits
                .check_coeff(&val, "visibility_local_rhs")
                .map_err(map_algebra_err)?;
            rhs.push(val);
        }
        let Some((particular, kernel_basis)) = self.solve_linear_system(
            &e_mat,
            m_i,
            &rhs,
            zero,
            &format!("patch `{}` local solve", patch.id),
        )?
        else {
            return Ok(None);
        };
        let step = mat_vec_bounded(&a_mat, &particular, zero, &limits, "visibility_local_step")
            .map_err(map_algebra_err)?;
        let mut a_out = Vec::with_capacity(x0.len());
        for (a, b) in x0.iter().zip(step) {
            let val = a.add_ref(&b);
            limits
                .check_coeff(&val, "visibility_local_a")
                .map_err(map_algebra_err)?;
            a_out.push(val);
        }
        let d_free = kernel_basis.len();
        let mut k_mat = vec![vec![zero.zero_like(); d_free]; m_i];
        for (col_idx, kv) in kernel_basis.iter().enumerate() {
            for (row_idx, val) in kv.iter().enumerate() {
                k_mat[row_idx][col_idx] = val.clone();
            }
        }
        let t_out = mat_mul_bounded(&a_mat, &k_mat, d_free, zero, &limits, "visibility_local_t")
            .map_err(map_algebra_err)?;
        Ok(Some((a_out, t_out)))
    }

    fn eval_shared_matching(
        &self,
        af: &VisibilityAffineSpec,
        local_affines: &[LocalAffineSolution<C>],
        h_mat: &[Vec<C>],
        s_mat: &[Vec<C>],
        layout: &AffineLayout<'_>,
        zero: &C,
    ) -> Result<Option<(FalseMatchCounterexample, Vec<C>)>, SilenceReason> {
        if layout.overlaps.is_empty() || h_mat.is_empty() {
            return Ok(None);
        }
        let total_x = layout.total_x;
        let total_free: usize = local_affines
            .iter()
            .map(|(_, t)| t.first().map_or(0, Vec::len))
            .sum();
        let mut a_stack = Vec::with_capacity(total_x);
        let mut t_block = vec![vec![zero.zero_like(); total_free]; total_x];
        let mut row_off = 0usize;
        let mut col_off = 0usize;
        for (a_i, t_i) in local_affines {
            a_stack.extend(a_i.iter().cloned());
            let cols_i = t_i.first().map_or(0, Vec::len);
            for (r, row) in t_i.iter().enumerate() {
                for (c, val) in row.iter().enumerate() {
                    t_block[row_off + r][col_off + c] = val.clone();
                }
            }
            row_off += a_i.len();
            col_off += cols_i;
        }

        let limits = crate::limits::active_limits();
        let witness_x = if s_mat.is_empty() {
            let h_a = mat_vec_bounded(h_mat, &a_stack, zero, &limits, "visibility_match_ha")
                .map_err(map_algebra_err)?;
            if h_a.iter().any(|v| !v.coeff_is_zero()) {
                Some(a_stack.clone())
            } else {
                let h_t = mat_mul_bounded(
                    h_mat,
                    &t_block,
                    total_free,
                    zero,
                    &limits,
                    "visibility_match_ht",
                )
                .map_err(map_algebra_err)?;
                if let Some(bad_col) =
                    (0..total_free).find(|&c| h_t.iter().any(|row| !row[c].coeff_is_zero()))
                {
                    let mut cand = Vec::with_capacity(total_x);
                    for r in 0..total_x {
                        let val = a_stack[r].add_ref(&t_block[r][bad_col]);
                        limits
                            .check_coeff(&val, "visibility_match_cand")
                            .map_err(map_algebra_err)?;
                        cand.push(val);
                    }
                    Some(cand)
                } else {
                    None
                }
            }
        } else if total_free == 0 {
            let s_a = mat_vec_bounded(s_mat, &a_stack, zero, &limits, "visibility_match_sa")
                .map_err(map_algebra_err)?;
            if s_a.iter().all(RingCoeff::coeff_is_zero)
                && mat_vec_bounded(h_mat, &a_stack, zero, &limits, "visibility_match_ha")
                    .map_err(map_algebra_err)?
                    .iter()
                    .any(|v| !v.coeff_is_zero())
            {
                Some(a_stack.clone())
            } else {
                None
            }
        } else {
            let st = mat_mul_bounded(
                s_mat,
                &t_block,
                total_free,
                zero,
                &limits,
                "visibility_match_st",
            )
            .map_err(map_algebra_err)?;
            let neg_sa: Vec<C> =
                mat_vec_bounded(s_mat, &a_stack, zero, &limits, "visibility_match_sa")
                    .map_err(map_algebra_err)?
                    .into_iter()
                    .map(|v| v.neg_ref())
                    .collect();
            match self.solve_linear_system(&st, total_free, &neg_sa, zero, "shared matching")? {
                None => None,
                Some((particular, kernel_basis)) => {
                    let tt0 = mat_vec_bounded(
                        &t_block,
                        &particular,
                        zero,
                        &limits,
                        "visibility_match_xpart",
                    )
                    .map_err(map_algebra_err)?;
                    let mut x_part = Vec::with_capacity(a_stack.len());
                    for (a, b) in a_stack.iter().zip(tt0) {
                        let val = a.add_ref(&b);
                        limits
                            .check_coeff(&val, "visibility_match_xpart")
                            .map_err(map_algebra_err)?;
                        x_part.push(val);
                    }
                    if mat_vec_bounded(h_mat, &x_part, zero, &limits, "visibility_match_hx")
                        .map_err(map_algebra_err)?
                        .iter()
                        .any(|v| !v.coeff_is_zero())
                    {
                        Some(x_part)
                    } else {
                        let mut bad_x = None;
                        for gv in &kernel_basis {
                            crate::control::check_cancelled_silence("visibility_match_ker")?;
                            let tg =
                                mat_vec_bounded(&t_block, gv, zero, &limits, "visibility_match_tg")
                                    .map_err(map_algebra_err)?;
                            if mat_vec_bounded(h_mat, &tg, zero, &limits, "visibility_match_htg")
                                .map_err(map_algebra_err)?
                                .iter()
                                .any(|v| !v.coeff_is_zero())
                            {
                                let mut cand = Vec::with_capacity(x_part.len());
                                for (a, b) in x_part.iter().zip(tg) {
                                    let val = a.add_ref(&b);
                                    limits
                                        .check_coeff(&val, "visibility_match_badx")
                                        .map_err(map_algebra_err)?;
                                    cand.push(val);
                                }
                                bad_x = Some(cand);
                                break;
                            }
                        }
                        bad_x
                    }
                }
            }
        };

        let Some(x_vec) = witness_x else {
            return Ok(None);
        };
        let mut selections = BTreeMap::new();
        for (p_idx, p) in af.patches.iter().enumerate() {
            let slice = &x_vec[layout.offsets[p_idx]..layout.offsets[p_idx] + p.coords.len()];
            selections.insert(
                p.id.clone(),
                slice.iter().map(ToString::to_string).collect(),
            );
        }
        let verified = verify_local_laws_on_x(af, layout.offsets, &x_vec, zero)
            && mat_vec_bounded(s_mat, &x_vec, zero, &limits, "visibility_verify")
                .map_err(map_algebra_err)?
                .iter()
                .all(RingCoeff::coeff_is_zero);
        for (i, ci, j, cj, coord) in layout.overlaps {
            let v1 = &x_vec[layout.offsets[*i] + *ci];
            let v2 = &x_vec[layout.offsets[*j] + *cj];
            if v1 != v2 {
                return Ok(Some((
                    FalseMatchCounterexample {
                        local_selections: selections,
                        row_ids: None,
                        mismatched_coord: coord.clone(),
                        left_patch: af.patches[*i].id.clone(),
                        left_value: v1.to_string(),
                        right_patch: af.patches[*j].id.clone(),
                        right_value: v2.to_string(),
                        verified,
                    },
                    x_vec,
                )));
            }
        }
        unreachable!("non-zero H * x must witness an overlap mismatch")
    }
}

pub(super) fn solve_affine(
    af: &VisibilityAffineSpec,
    domain: &CoeffDomain,
    clauses: &mut Vec<MathClause>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(VisibilityOutcomeDetail, bool), SilenceReason> {
    match domain {
        CoeffDomain::Q => {
            solve_affine_with_backend(af, &Rat::zero(), &FieldBackend, clauses, checks)
        }
        CoeffDomain::Fp(p) => {
            let zero = FpElem::try_zero(p.clone()).map_err(|e| {
                SilenceReason::from_algebra_with(e, |_| SilenceReason::UnsupportedCoeffRing {
                    domain: domain.clone(),
                    detail: format!("non-prime modulus {p}"),
                })
            })?;
            solve_affine_with_backend(af, &zero, &FieldBackend, clauses, checks)
        }
        CoeffDomain::Z => {
            solve_affine_with_backend(af, &BigInt::zero(), &ZBackend, clauses, checks)
        }
    }
}

struct MaskEval<C> {
    patches: Vec<PatchVisibilityResult>,
    vis_cxs: Vec<(usize, Vec<C>, VisibilityCounterexample)>,
    false_match: Option<(FalseMatchCounterexample, Vec<C>)>,
}

impl<C> MaskEval<C> {
    fn is_ok(&self) -> bool {
        self.vis_cxs.is_empty() && self.false_match.is_none()
    }
}

struct AffineMaskCtx<'a, C: AffineScalar, B: AffineBackend<C>> {
    af: &'a VisibilityAffineSpec,
    empty_flags: &'a [bool],
    local_affines: Option<&'a [LocalAffineSolution<C>]>,
    layout: &'a AffineLayout<'a>,
    h_mat: &'a [Vec<C>],
    zero: &'a C,
    backend: &'a B,
}

fn eval_affine_mask<C: AffineScalar, B: AffineBackend<C>>(
    ctx: &AffineMaskCtx<'_, C, B>,
    active: &[bool],
) -> Result<MaskEval<C>, SilenceReason> {
    let mut patches = Vec::with_capacity(ctx.af.patches.len());
    let mut vis_cxs = Vec::new();
    for (p_idx, patch) in ctx.af.patches.iter().enumerate() {
        let r_mat = build_patch_r_mat(ctx.af, p_idx, active, ctx.zero);
        let (res, diff) =
            ctx.backend
                .eval_patch_visibility(patch, &r_mat, ctx.empty_flags[p_idx], ctx.zero)?;
        if let (Some(cx), Some(dvec)) = (res.visibility_counterexample.clone(), diff) {
            vis_cxs.push((p_idx, dvec, cx));
        }
        patches.push(res);
    }
    let false_match = if let Some(locs) = ctx.local_affines {
        let s_mat = build_s_matrix(ctx.af, ctx.layout, active, ctx.zero);
        ctx.backend
            .eval_shared_matching(ctx.af, locs, ctx.h_mat, &s_mat, ctx.layout, ctx.zero)?
    } else {
        None
    };
    Ok(MaskEval {
        patches,
        vis_cxs,
        false_match,
    })
}

fn separating_for_vis<C: AffineScalar>(
    af: &VisibilityAffineSpec,
    patch_idx: usize,
    diff_vec: &[C],
    active: &[bool],
    zero: &C,
) -> Vec<String> {
    let patch = &af.patches[patch_idx];
    af.candidates
        .iter()
        .enumerate()
        .filter(|(c_idx, cand)| {
            !active[*c_idx]
                && candidate_patch_r_mat(patch, cand, zero).is_some_and(|rc| {
                    mat_vec(&rc, diff_vec, zero)
                        .iter()
                        .any(|v| !v.coeff_is_zero())
                })
        })
        .map(|(_, c)| c.id.clone())
        .collect()
}

fn separating_for_fm<C: AffineScalar>(
    af: &VisibilityAffineSpec,
    layout: &AffineLayout<'_>,
    x_vec: &[C],
    active: &[bool],
    zero: &C,
) -> Vec<String> {
    af.candidates
        .iter()
        .enumerate()
        .filter(|(c_idx, cand)| {
            if active[*c_idx] {
                return false;
            }
            if let VisibilityAffineCandidateKind::Shared {
                p1,
                p2,
                on_coords,
                matrix,
            } = &cand.kind
            {
                let mut rows = Vec::new();
                append_shared_diff_rows(af, layout, (p1, p2, on_coords, matrix), zero, &mut rows);
                mat_vec(&rows, x_vec, zero)
                    .iter()
                    .any(|v| !v.coeff_is_zero())
            } else {
                false
            }
        })
        .map(|(_, c)| c.id.clone())
        .collect()
}

fn solve_affine_with_backend<C: AffineScalar, B: AffineBackend<C>>(
    af: &VisibilityAffineSpec,
    zero: &C,
    backend: &B,
    clauses: &mut Vec<MathClause>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(VisibilityOutcomeDetail, bool), SilenceReason> {
    clauses.push(MathClause::AatCh20Set20Dot18);
    clauses.push(MathClause::AatCh20Thm20Dot19);
    clauses.push(MathClause::AatCh20Ex20Dot20);
    clauses.push(MathClause::AatCh20Const20Dot21);
    clauses.push(MathClause::AatCh20Thm20Dot22);
    clauses.push(MathClause::AatCh20Ex20Dot23);
    clauses.push(MathClause::AatCh20Set20Dot24);
    clauses.push(MathClause::AatCh20Thm20Dot25);

    let limits = crate::limits::active_limits();
    if af.candidates.len() > limits.max_visibility_candidates {
        let detail = format!(
            "candidate count {} exceeds max_visibility_candidates ({})",
            af.candidates.len(),
            limits.max_visibility_candidates
        );
        checks.push(ApplicabilityCheck::failed(
            "visibility_candidate_cap",
            MathClause::AatCh20Set20Dot24,
            &detail,
        ));
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_visibility_candidates".to_owned(),
            limit: limits.max_visibility_candidates as u64,
            observed: af.candidates.len() as u64,
            detail,
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "visibility_candidate_cap",
        MathClause::AatCh20Set20Dot24,
    ));

    let patch_pos: HashMap<&str, usize> = af
        .patches
        .iter()
        .enumerate()
        .map(|(i, p)| (p.id.as_str(), i))
        .collect();
    let total_x: usize = af.patches.iter().map(|p| p.coords.len()).sum();
    let (offsets, overlaps, h_mat) = build_overlaps_and_h(af, zero);
    let layout = AffineLayout {
        patch_pos: &patch_pos,
        offsets: &offsets,
        total_x,
        overlaps: &overlaps,
    };

    let mut local_sols = Vec::with_capacity(af.patches.len());
    let mut empty_patches = Vec::new();
    let mut empty_flags = Vec::with_capacity(af.patches.len());
    for p in &af.patches {
        let sol = backend.solve_patch_local(p, zero)?;
        let is_empty = sol.is_none();
        if is_empty {
            empty_patches.push(p.id.clone());
        }
        empty_flags.push(is_empty);
        if let Some(s) = sol {
            local_sols.push(s);
        }
    }
    let local_affines = empty_patches.is_empty().then_some(local_sols.as_slice());
    if !empty_patches.is_empty() {
        clauses.push(MathClause::AatCh20Prop20Dot26);
    }

    let mask_ctx = AffineMaskCtx {
        af,
        empty_flags: &empty_flags,
        local_affines,
        layout: &layout,
        h_mat: &h_mat,
        zero,
        backend,
    };
    let empty_mask = vec![false; af.candidates.len()];
    let init_eval = eval_affine_mask(&mask_ctx, &empty_mask)?;
    let initial_locally_visible = init_eval.vis_cxs.is_empty();
    let initial_shared_faithful = init_eval.false_match.is_none();
    let false_match_cx = init_eval.false_match.as_ref().map(|(cx, _)| cx.clone());

    let weighted = af.candidates.iter().all(|c| c.cost.is_some());

    if init_eval.is_ok() {
        let min_cost_completions = if weighted {
            vec![WeightedCompletionEntry {
                candidates: Vec::new(),
                total_cost: "0".to_owned(),
            }]
        } else {
            Vec::new()
        };
        let detail = VisibilityOutcomeDetail {
            mode: "affine".to_owned(),
            initial_locally_visible,
            initial_shared_faithful,
            patches: init_eval.patches,
            empty_local_solution_patches: empty_patches,
            false_match_counterexample: false_match_cx,
            completion_exists: true,
            minimal_completions: vec![Vec::new()],
            min_cost_completions,
            unresolved_counterexample: None,
            reevaluation: ReevalCheck {
                checked: true,
                matched: true,
                detail: "verified empty completion satisfies affine visibility conditions"
                    .to_owned(),
            },
        };
        return Ok((detail, true));
    }

    // Step A: 全候補投入で成立するかを先に判定（例 20.27 の不存在判定）。
    let full_mask = vec![true; af.candidates.len()];
    let full_eval = eval_affine_mask(&mask_ctx, &full_mask)?;
    if !full_eval.is_ok() {
        clauses.push(MathClause::AatCh20Ex20Dot27);
        let unresolved = if let Some((_, _, cx)) = full_eval.vis_cxs.into_iter().next() {
            UnresolvedVisibilityCounterexample::Visibility(cx)
        } else {
            let (cx, _) = full_eval.false_match.expect("not ok implies false match");
            UnresolvedVisibilityCounterexample::FalseMatch(cx)
        };
        let detail = VisibilityOutcomeDetail {
            mode: "affine".to_owned(),
            initial_locally_visible,
            initial_shared_faithful,
            patches: init_eval.patches,
            empty_local_solution_patches: empty_patches,
            false_match_counterexample: false_match_cx,
            completion_exists: false,
            minimal_completions: Vec::new(),
            min_cost_completions: Vec::new(),
            unresolved_counterexample: Some(unresolved),
            reevaluation: ReevalCheck {
                checked: true,
                matched: true,
                detail: "verified full candidate union still yields unresolved counterexample"
                    .to_owned(),
            },
        };
        return Ok((detail, false));
    }

    // Step C: 厳密陰的ヒット集合ループ（定理 20.25）。
    let mut hyperedges: Vec<Vec<String>> = Vec::new();
    for (p_idx, dvec, _) in &init_eval.vis_cxs {
        hyperedges.push(separating_for_vis(af, *p_idx, dvec, &empty_mask, zero));
    }
    if let Some((_, x_vec)) = &init_eval.false_match {
        hyperedges.push(separating_for_fm(af, &layout, x_vec, &empty_mask, zero));
    }

    let universe: Vec<String> = af.candidates.iter().map(|c| c.id.clone()).collect();
    let weights = if weighted {
        Some(
            af.candidates
                .iter()
                .map(|c| (c.id.clone(), c.cost.clone().unwrap()))
                .collect::<BTreeMap<String, Rat>>(),
        )
    } else {
        None
    };
    let cand_pos: HashMap<&str, usize> = af
        .candidates
        .iter()
        .enumerate()
        .map(|(i, c)| (c.id.as_str(), i))
        .collect();

    let mut steps = 0usize;
    let mut hs_steps_used = 0usize;
    let (minimal_sets, min_cost_sets) = loop {
        crate::control::check_cancelled_silence("visibility_affine_loop")?;
        steps += 1;
        if steps > limits.max_subset_steps {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_subset_steps".to_owned(),
                limit: limits.max_subset_steps as u64,
                observed: steps as u64,
                detail: format!(
                    "visibility completion loop exceeded max_subset_steps ({})",
                    limits.max_subset_steps
                ),
            });
        }
        let remaining_hs = limits.max_hitting_set_steps.saturating_sub(hs_steps_used);
        if remaining_hs == 0 {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_hitting_set_steps".to_owned(),
                limit: limits.max_hitting_set_steps as u64,
                observed: hs_steps_used.saturating_add(1) as u64,
                detail: format!(
                    "visibility completion cumulative hitting-set steps exhausted ({})",
                    limits.max_hitting_set_steps
                ),
            });
        }
        let hs = enumerate_minimal_hitting_sets(&HittingSetInput {
            universe: universe.clone(),
            hyperedges: hyperedges.clone(),
            weights: weights.clone(),
            max_steps: remaining_hs,
            max_results: limits.max_hitting_set_results,
        })
        .map_err(|e| match e {
            crate::algebra::poly::AlgebraError::ResourceLimitExceeded {
                ref limit_name,
                observed,
                detail,
                ..
            } if limit_name == "max_hitting_set_steps" => SilenceReason::ResourceLimitExceeded {
                limit_name: limit_name.clone(),
                limit: limits.max_hitting_set_steps as u64,
                observed: hs_steps_used.saturating_add(observed as usize) as u64,
                detail,
            },
            other => map_algebra_err(other),
        })?;

        let HittingSetOutcome::Enumerated {
            minimal_sets,
            min_cost_sets,
            steps_used,
            ..
        } = hs
        else {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: "unexpected empty hyperedge after full-union check".to_owned(),
            });
        };
        hs_steps_used = hs_steps_used.saturating_add(steps_used);

        let mut added_edge = false;
        for subset in &minimal_sets {
            crate::control::check_cancelled_silence("visibility_affine_subset")?;
            let mut mask = vec![false; af.candidates.len()];
            for cid in subset {
                mask[cand_pos[cid.as_str()]] = true;
            }
            let ev = eval_affine_mask(&mask_ctx, &mask)?;
            if let Some((p_idx, dvec, _)) = ev.vis_cxs.into_iter().next() {
                hyperedges.push(separating_for_vis(af, p_idx, &dvec, &mask, zero));
                added_edge = true;
                break;
            }
            if let Some((_, x_vec)) = ev.false_match {
                hyperedges.push(separating_for_fm(af, &layout, &x_vec, &mask, zero));
                added_edge = true;
                break;
            }
        }
        if !added_edge {
            break (minimal_sets, min_cost_sets);
        }
    };

    // 独立再評価検算: 全極小補完の成立と極小性（単元除去での破綻）を検証。
    let mut reeval_ok = true;
    let mut reeval_msg = format!(
        "independently verified {} minimal affine completion(s) for sufficiency and strict minimality",
        minimal_sets.len()
    );
    'outer: for subset in &minimal_sets {
        crate::control::check_cancelled_silence("visibility_affine_reeval")?;
        let mut mask = vec![false; af.candidates.len()];
        for cid in subset {
            mask[cand_pos[cid.as_str()]] = true;
        }
        let ev = eval_affine_mask(&mask_ctx, &mask)?;
        if !ev.is_ok() {
            reeval_ok = false;
            reeval_msg = format!("completion {:?} failed sufficiency reevaluation", subset);
            break;
        }
        for drop_id in subset {
            let mut sub_mask = mask.clone();
            sub_mask[cand_pos[drop_id.as_str()]] = false;
            let sub_ev = eval_affine_mask(&mask_ctx, &sub_mask)?;
            if sub_ev.is_ok() {
                reeval_ok = false;
                reeval_msg = format!(
                    "completion {:?} is not minimal (still sufficient without `{drop_id}`)",
                    subset
                );
                break 'outer;
            }
        }
    }

    let min_cost_completions = min_cost_sets
        .into_iter()
        .map(|(candidates, total_cost)| WeightedCompletionEntry {
            candidates,
            total_cost: total_cost.to_string(),
        })
        .collect();

    let detail = VisibilityOutcomeDetail {
        mode: "affine".to_owned(),
        initial_locally_visible,
        initial_shared_faithful,
        patches: init_eval.patches,
        empty_local_solution_patches: empty_patches,
        false_match_counterexample: false_match_cx,
        completion_exists: true,
        minimal_completions: minimal_sets,
        min_cost_completions,
        unresolved_counterexample: None,
        reevaluation: ReevalCheck {
            checked: true,
            matched: reeval_ok,
            detail: reeval_msg,
        },
    };
    Ok((detail, reeval_ok))
}
