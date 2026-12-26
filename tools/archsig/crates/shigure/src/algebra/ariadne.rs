//! AAT 第11章 §11.4 定理11.7: アリアドネ局所消去表現 $\mathcal I_i = R_i \times N_i$ と木分解階層合成。
//!
//! 非共有常時許容変数 $X_i$ を各パッチで一度だけ局所消去し、公開関係 $R_i$・内部核 $N_i$・
//! 線形切断復元写像 $\mathrm{rec}_i$ を構成する。木分解に沿った合成と括弧づけ順序の変更は
//! 大域解空間・検算・復元値に対して自然同型のもとで完全に不変である（定理11.7 第3・第4段階）。

use crate::algebra::artin::check_same_ring;
use crate::algebra::hitting_set::{
    HittingSetInput, HittingSetOutcome, enumerate_minimal_hitting_sets,
};
use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::RingCoeff;
use crate::algebra::syzygy::FieldCoeff;
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use std::collections::{BTreeMap, BTreeSet};

/// パッチ `patch_id` の局所アフィン連立方程式 $\sum_k a_k x_{\text{var\_indices}[k]} = r$。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AriadnePatchInput<C: RingCoeff> {
    pub patch_id: String,
    /// このパッチが出現させる大域変数インデックス列（昇順一意推奨）。
    pub var_indices: Vec<usize>,
    /// 各方程式 `(row_coeffs_over_var_indices, rhs)`。
    pub equations: Vec<(Vec<C>, C)>,
}

/// パッチまたは中間合併頂点の局所要約 $\mathcal I_A = R_A \times N_A$ と復元切断 $\mathrm{rec}_A$。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AriadneLocalSummary<C: RingCoeff> {
    pub patch_id: String,
    /// 局所消去された内部変数インデックス（大域インデックス、昇順）。
    pub internal_vars: Vec<usize>,
    /// 外部・後段へ公開される変数インデックス（共有変数・候補変数、大域インデックス、昇順）。
    pub public_vars: Vec<usize>,
    /// 公開関係 $R_A = \{z : \pi_A F_A z = \pi_A r_A\}$ の正規化 RREF 方程式群。
    pub public_equations: Vec<(Vec<C>, C)>,
    /// `0 = 1` により公開関係が空（不整合）であるか。
    pub public_inconsistent: bool,
    /// 不整合時の双対汎関数 $\lambda$（元の方程式行に対する線形結合で $\lambda \cdot (D|F) = 0, \lambda \cdot r = 1$）。
    pub inconsistency_cert: Option<Vec<C>>,
    /// 復元定数項 $s_A(r_A)$（長さ `internal_vars.len()`）。
    pub rec_const: Vec<C>,
    /// 復元線形部 $-s_A(F_A)$（`internal_vars.len() x public_vars.len()`）。
    pub rec_from_z: Vec<Vec<C>>,
    /// 内部核基底 $N_A = \ker D_A$（各ベクトル長さ `internal_vars.len()`）。
    pub internal_kernel_basis: Vec<Vec<C>>,
    /// $D_A s_A D_A = D_A$ および $\forall k \in N_A,\, D_A k = 0$ の代数検算結果。
    pub section_verified: bool,
}

/// アリアドネ階層合成木。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AriadneMergeNode {
    Leaf(usize),
    Merge {
        id: String,
        children: Vec<AriadneMergeNode>,
        eliminated_vars: Vec<usize>,
        public_vars: Vec<usize>,
    },
}

/// アリアドネ木全体の結果（全葉・中間頂点の要約と根の公開系）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AriadneTreeResult<C: RingCoeff> {
    pub tree: AriadneMergeNode,
    pub leaf_summaries: Vec<AriadneLocalSummary<C>>,
    pub merge_summaries: Vec<AriadneLocalSummary<C>>,
    pub root_vars: Vec<usize>,
    pub root_equations: Vec<(Vec<C>, C)>,
    pub root_inconsistent: bool,
    pub root_inconsistency_cert: Option<Vec<C>>,
    pub tree_depth: usize,
}

/// 全パッチから変数を $(X_i, Z_i)$ に分割する（$v \in X_i \iff \text{patch\_count}(v)=1 \land v \notin \mathsf E$）。
pub fn partition_patch_vars<C: RingCoeff>(
    patches: &[AriadnePatchInput<C>],
    candidate_vars: &BTreeSet<usize>,
) -> Vec<(Vec<usize>, Vec<usize>)> {
    let mut counts: BTreeMap<usize, usize> = BTreeMap::new();
    for p in patches {
        let uniq: BTreeSet<usize> = p.var_indices.iter().copied().collect();
        for v in uniq {
            *counts.entry(v).or_insert(0) += 1;
        }
    }
    patches
        .iter()
        .map(|p| {
            let uniq: BTreeSet<usize> = p.var_indices.iter().copied().collect();
            let mut internal = Vec::new();
            let mut public = Vec::new();
            for v in uniq {
                if counts.get(&v).copied().unwrap_or(0) == 1 && !candidate_vars.contains(&v) {
                    internal.push(v);
                } else {
                    public.push(v);
                }
            }
            (internal, public)
        })
        .collect()
}

pub(crate) type RowOpsRref<C> = (Vec<Vec<C>>, Vec<Vec<C>>, Vec<usize>);
pub(crate) type CanonAffineEqs<C> = (Vec<(Vec<C>, C)>, bool, Option<Vec<C>>);

/// 行追跡付き Gauss-Jordan 簡約を実行し `[E * M | E]` の形で `E` を返す（`m x (cols + m)`）。
pub(crate) fn rref_with_row_ops<C: FieldCoeff>(
    matrix: &[Vec<C>],
    cols: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<RowOpsRref<C>, AlgebraError> {
    let m = matrix.len();
    let one = zero.one_like();
    let mut left: Vec<Vec<C>> = Vec::with_capacity(m);
    let mut e_mat: Vec<Vec<C>> = Vec::with_capacity(m);
    for (r_idx, row) in matrix.iter().enumerate() {
        if row.len() != cols {
            return Err(AlgebraError::ArityMismatch {
                expected: cols,
                actual: row.len(),
            });
        }
        let mut l_row = Vec::with_capacity(cols);
        for v in row {
            check_same_ring(zero, v)?;
            limits.check_coeff(v, "ariadne rref input")?;
            l_row.push(v.clone());
        }
        let mut e_row = vec![zero.zero_like(); m];
        e_row[r_idx] = one.clone();
        left.push(l_row);
        e_mat.push(e_row);
    }

    let mut pivot_cols = Vec::new();
    let mut pivot_row = 0usize;
    for col in 0..cols {
        if col & 7 == 0 {
            crate::control::check_cancelled("ariadne_rref")?;
        }
        if pivot_row >= m {
            break;
        }
        let Some(found) = (pivot_row..m).find(|&r| !left[r][col].coeff_is_zero()) else {
            continue;
        };
        left.swap(pivot_row, found);
        e_mat.swap(pivot_row, found);
        let inv = left[pivot_row][col]
            .coeff_inv()
            .expect("nonzero field pivot has inverse");
        for val in &mut left[pivot_row][col..cols] {
            *val = val.mul_ref(&inv);
            limits.check_coeff(val, "ariadne rref normalize left")?;
        }
        for val in &mut e_mat[pivot_row] {
            *val = val.mul_ref(&inv);
            limits.check_coeff(val, "ariadne rref normalize E")?;
        }
        let piv_l = left[pivot_row][col..cols].to_vec();
        let piv_e = e_mat[pivot_row].clone();
        for r in 0..m {
            if r == pivot_row || left[r][col].coeff_is_zero() {
                continue;
            }
            let factor = left[r][col].clone();
            for (dst, pv) in left[r][col..cols].iter_mut().zip(&piv_l) {
                let prod = factor.mul_ref(pv);
                *dst = dst.sub_ref(&prod);
                limits.check_coeff(dst, "ariadne rref elim left")?;
            }
            left[r][col] = zero.zero_like();
            for (dst, pv) in e_mat[r].iter_mut().zip(&piv_e) {
                let prod = factor.mul_ref(pv);
                *dst = dst.sub_ref(&prod);
                limits.check_coeff(dst, "ariadne rref elim E")?;
            }
        }
        pivot_cols.push(col);
        pivot_row += 1;
    }
    Ok((left, e_mat, pivot_cols))
}

/// `A z = b` を正規化 RREF（定数 0=0 除去、`0 = c != 0` 時は不整合証明 $\lambda$ 付き）にする。
pub(crate) fn canonicalize_affine_equations<C: FieldCoeff>(
    equations: &[(Vec<C>, C)],
    num_vars: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<CanonAffineEqs<C>, AlgebraError> {
    if equations.is_empty() {
        return Ok((Vec::new(), false, None));
    }
    let m = equations.len();
    let mut lhs_mat = Vec::with_capacity(m);
    let mut rhs_vec = Vec::with_capacity(m);
    for (row, rhs) in equations {
        if row.len() != num_vars {
            return Err(AlgebraError::ArityMismatch {
                expected: num_vars,
                actual: row.len(),
            });
        }
        check_same_ring(zero, rhs)?;
        limits.check_coeff(rhs, "ariadne canon rhs")?;
        lhs_mat.push(row.clone());
        rhs_vec.push(rhs.clone());
    }
    let (u_mat, e_mat, pivot_cols) = rref_with_row_ops(&lhs_mat, num_vars, zero, limits)?;
    let rank = pivot_cols.len();
    for e_row in e_mat.iter().take(m).skip(rank) {
        let mut r_val = zero.zero_like();
        for (j, coeff) in e_row.iter().enumerate() {
            if !coeff.coeff_is_zero() && !rhs_vec[j].coeff_is_zero() {
                r_val = r_val.add_ref(&coeff.mul_ref(&rhs_vec[j]));
                limits.check_coeff(&r_val, "ariadne canon cert check")?;
            }
        }
        if !r_val.coeff_is_zero() {
            let inv = r_val.coeff_inv().expect("nonzero rhs pairing");
            let cert: Vec<C> = e_row.iter().map(|c| c.mul_ref(&inv)).collect();
            return Ok((Vec::new(), true, Some(cert)));
        }
    }
    let mut canon_eqs = Vec::with_capacity(rank);
    for r_idx in 0..rank {
        let mut r_val = zero.zero_like();
        for (j, coeff) in e_mat[r_idx].iter().enumerate() {
            if !coeff.coeff_is_zero() && !rhs_vec[j].coeff_is_zero() {
                r_val = r_val.add_ref(&coeff.mul_ref(&rhs_vec[j]));
                limits.check_coeff(&r_val, "ariadne canon row rhs")?;
            }
        }
        canon_eqs.push((u_mat[r_idx].clone(), r_val));
    }
    Ok((canon_eqs, false, None))
}

/// 単一パッチ（または中間系）の局所消去 $\mathcal I_i = R_i \times N_i$ と復元切断 $\mathrm{rec}_i$ を構成する。
pub fn eliminate_local_patch<C: FieldCoeff>(
    patch: &AriadnePatchInput<C>,
    internal_vars: &[usize],
    public_vars: &[usize],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<AriadneLocalSummary<C>, AlgebraError> {
    crate::control::check_cancelled("ariadne_eliminate_local_patch")?;
    let mut x_sorted: Vec<usize> = internal_vars.to_vec();
    x_sorted.sort_unstable();
    x_sorted.dedup();
    let mut z_sorted: Vec<usize> = public_vars.to_vec();
    z_sorted.sort_unstable();
    z_sorted.dedup();

    let n_x = x_sorted.len();
    let n_z = z_sorted.len();
    let x_pos: BTreeMap<usize, usize> = x_sorted.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    let z_pos: BTreeMap<usize, usize> = z_sorted.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    let mut p_var_map: BTreeMap<usize, usize> = BTreeMap::new();
    for (i, &v) in patch.var_indices.iter().enumerate() {
        if p_var_map.insert(v, i).is_some() {
            return Err(AlgebraError::OutOfScope {
                detail: format!(
                    "duplicate variable index {v} in Ariadne patch `{}`",
                    patch.patch_id
                ),
            });
        }
    }

    let m = patch.equations.len();
    let mut d_mat = vec![vec![zero.zero_like(); n_x]; m];
    let mut f_mat = vec![vec![zero.zero_like(); n_z]; m];
    let mut r_vec = vec![zero.zero_like(); m];

    for (ri, (row, rhs)) in patch.equations.iter().enumerate() {
        if row.len() != patch.var_indices.len() {
            return Err(AlgebraError::ArityMismatch {
                expected: patch.var_indices.len(),
                actual: row.len(),
            });
        }
        check_same_ring(zero, rhs)?;
        r_vec[ri] = rhs.clone();
        for (&gvar, &lidx) in &p_var_map {
            let c = &row[lidx];
            if c.coeff_is_zero() {
                continue;
            }
            if let Some(&xi) = x_pos.get(&gvar) {
                d_mat[ri][xi] = d_mat[ri][xi].add_ref(c);
            } else if let Some(&zi) = z_pos.get(&gvar) {
                f_mat[ri][zi] = f_mat[ri][zi].add_ref(c);
            } else {
                return Err(AlgebraError::OutOfScope {
                    detail: format!("variable index {gvar} missing from Ariadne X/Z partition"),
                });
            }
        }
    }

    if m == 0 {
        let one = zero.one_like();
        let kernel: Vec<Vec<C>> = (0..n_x)
            .map(|c| {
                let mut v = vec![zero.zero_like(); n_x];
                v[c] = one.clone();
                v
            })
            .collect();
        return Ok(AriadneLocalSummary {
            patch_id: patch.patch_id.clone(),
            internal_vars: x_sorted,
            public_vars: z_sorted,
            public_equations: Vec::new(),
            public_inconsistent: false,
            inconsistency_cert: None,
            rec_const: vec![zero.zero_like(); n_x],
            rec_from_z: vec![vec![zero.zero_like(); n_z]; n_x],
            internal_kernel_basis: kernel,
            section_verified: true,
        });
    }

    let (u_mat, e_mat, pivot_x_cols) = rref_with_row_ops(&d_mat, n_x, zero, limits)?;
    let rank_d = pivot_x_cols.len();

    // 1. 切断 s_i: (s_i(b))_{c_k} = (E * b)_k, 非ピボット列は 0
    let mut rec_const = vec![zero.zero_like(); n_x];
    let mut rec_from_z = vec![vec![zero.zero_like(); n_z]; n_x];
    for (k_row, &x_col) in pivot_x_cols.iter().enumerate() {
        let mut s_r = zero.zero_like();
        for (j, e_kj) in e_mat[k_row].iter().enumerate() {
            if !e_kj.coeff_is_zero() && !r_vec[j].coeff_is_zero() {
                s_r = s_r.add_ref(&e_kj.mul_ref(&r_vec[j]));
                limits.check_coeff(&s_r, "ariadne rec_const")?;
            }
        }
        rec_const[x_col] = s_r;
        for z_col in 0..n_z {
            let mut s_f = zero.zero_like();
            for (j, e_kj) in e_mat[k_row].iter().enumerate() {
                if !e_kj.coeff_is_zero() && !f_mat[j][z_col].coeff_is_zero() {
                    s_f = s_f.add_ref(&e_kj.mul_ref(&f_mat[j][z_col]));
                    limits.check_coeff(&s_f, "ariadne rec_from_z")?;
                }
            }
            rec_from_z[x_col][z_col] = s_f.neg_ref();
        }
    }

    // 2. 内部核基底 N_i = ker D_i
    let one = zero.one_like();
    let pivot_set: BTreeSet<usize> = pivot_x_cols.iter().copied().collect();
    let mut kernel_basis = Vec::with_capacity(n_x.saturating_sub(rank_d));
    for free_col in 0..n_x {
        if pivot_set.contains(&free_col) {
            continue;
        }
        let mut vec_k = vec![zero.zero_like(); n_x];
        vec_k[free_col] = one.clone();
        for (k_row, &p_col) in pivot_x_cols.iter().enumerate() {
            if !u_mat[k_row][free_col].coeff_is_zero() {
                vec_k[p_col] = u_mat[k_row][free_col].neg_ref();
            }
        }
        kernel_basis.push(vec_k);
    }

    // 3. 公開関係 R_i: (pi_i F_i) z = pi_i r_i （pi_i = E_{rank_d..m}）
    let mut raw_pub_eqs = Vec::with_capacity(m - rank_d);
    for e_row in e_mat.iter().take(m).skip(rank_d) {
        let mut z_row = vec![zero.zero_like(); n_z];
        let mut z_rhs = zero.zero_like();
        for (j, e_rj) in e_row.iter().enumerate() {
            if e_rj.coeff_is_zero() {
                continue;
            }
            if !r_vec[j].coeff_is_zero() {
                z_rhs = z_rhs.add_ref(&e_rj.mul_ref(&r_vec[j]));
                limits.check_coeff(&z_rhs, "ariadne pi_i r_i")?;
            }
            for z_col in 0..n_z {
                if !f_mat[j][z_col].coeff_is_zero() {
                    z_row[z_col] = z_row[z_col].add_ref(&e_rj.mul_ref(&f_mat[j][z_col]));
                    limits.check_coeff(&z_row[z_col], "ariadne pi_i F_i")?;
                }
            }
        }
        raw_pub_eqs.push((z_row, z_rhs));
    }

    let (public_equations, public_inconsistent, pub_cert) =
        canonicalize_affine_equations(&raw_pub_eqs, n_z, zero, limits)?;
    let inconsistency_cert = pub_cert.map(|c_pub| {
        let mut orig_cert = vec![zero.zero_like(); m];
        for (idx, c_val) in c_pub.iter().enumerate() {
            if c_val.coeff_is_zero() {
                continue;
            }
            let e_row = &e_mat[rank_d + idx];
            for (j, e_rj) in e_row.iter().enumerate() {
                orig_cert[j] = orig_cert[j].add_ref(&c_val.mul_ref(e_rj));
            }
        }
        orig_cert
    });

    // 4. 独立検算: D_i * s_i(col_l(D_i)) == col_l(D_i) かつ D_i * k == 0
    let section_verified =
        verify_section_and_kernel(&d_mat, &e_mat, &pivot_x_cols, &kernel_basis, zero);

    Ok(AriadneLocalSummary {
        patch_id: patch.patch_id.clone(),
        internal_vars: x_sorted,
        public_vars: z_sorted,
        public_equations,
        public_inconsistent,
        inconsistency_cert,
        rec_const,
        rec_from_z,
        internal_kernel_basis: kernel_basis,
        section_verified,
    })
}

fn verify_section_and_kernel<C: RingCoeff>(
    d_mat: &[Vec<C>],
    e_mat: &[Vec<C>],
    pivot_x_cols: &[usize],
    kernel_basis: &[Vec<C>],
    zero: &C,
) -> bool {
    let m = d_mat.len();
    let n_x = d_mat.first().map_or(0, Vec::len);
    for col in 0..n_x {
        // x_sec = s_i(col(D_i))
        let mut x_sec = vec![zero.zero_like(); n_x];
        for (k_row, &p_col) in pivot_x_cols.iter().enumerate() {
            let mut acc = zero.zero_like();
            for j in 0..m {
                acc = acc.add_ref(&e_mat[k_row][j].mul_ref(&d_mat[j][col]));
            }
            x_sec[p_col] = acc;
        }
        for d_row in d_mat.iter().take(m) {
            let mut dx = zero.zero_like();
            for (c_idx, x_val) in x_sec.iter().enumerate() {
                dx = dx.add_ref(&d_row[c_idx].mul_ref(x_val));
            }
            if dx != d_row[col] {
                return false;
            }
        }
    }
    for k_vec in kernel_basis {
        for d_row in d_mat {
            let mut acc = zero.zero_like();
            for (d_c, k_c) in d_row.iter().zip(k_vec) {
                acc = acc.add_ref(&d_c.mul_ref(k_c));
            }
            if !acc.coeff_is_zero() {
                return false;
            }
        }
    }
    true
}

/// 葉パッチ集合と候補変数 $\mathsf E$ から決定論的最小次数合併木を構成する。
///
/// 変数ごとのアクティブ出現回数 `var_count` と非候補変数の隣接表 `non_cand_adj` を
/// 増分更新することで、従来の $O(m^4)$ 全対比較・外部集合再構築を回避し、
/// 疎なパッチグラフ上で準線形〜$O(m \log m)$ で決定論的な合併木を構築する。
pub fn build_ariadne_merge_tree(
    leaf_public_vars: &[Vec<usize>],
    candidate_vars: &BTreeSet<usize>,
) -> AriadneMergeNode {
    if leaf_public_vars.is_empty() {
        return AriadneMergeNode::Merge {
            id: "merge_empty".to_owned(),
            children: Vec::new(),
            eliminated_vars: Vec::new(),
            public_vars: Vec::new(),
        };
    }
    if leaf_public_vars.len() == 1 {
        let mut avail: BTreeSet<usize> = leaf_public_vars[0].iter().copied().collect();
        let mut elim = Vec::new();
        let mut rem = Vec::new();
        for v in avail.drain_first_compat() {
            if candidate_vars.contains(&v) {
                rem.push(v);
            } else {
                elim.push(v);
            }
        }
        if elim.is_empty() {
            return AriadneMergeNode::Leaf(0);
        }
        return AriadneMergeNode::Merge {
            id: "merge_root_0".to_owned(),
            children: vec![AriadneMergeNode::Leaf(0)],
            eliminated_vars: elim,
            public_vars: rem,
        };
    }

    // 安定ノード ID 付きのアクティブ部分木一覧・変数出現回数・非候補変数の隣接集合
    let mut active: BTreeMap<usize, (AriadneMergeNode, BTreeSet<usize>, usize)> = BTreeMap::new();
    let mut var_count: BTreeMap<usize, usize> = BTreeMap::new();
    let mut non_cand_adj: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();

    for (i, vs) in leaf_public_vars.iter().enumerate() {
        let vset: BTreeSet<usize> = vs.iter().copied().collect();
        for &v in &vset {
            *var_count.entry(v).or_insert(0) += 1;
            if !candidate_vars.contains(&v) {
                non_cand_adj.entry(v).or_default().insert(i);
            }
        }
        active.insert(i, (AriadneMergeNode::Leaf(i), vset, 1));
    }

    let mut next_id = leaf_public_vars.len();
    let mut step = 0usize;
    let mut candidate_pairs: BTreeSet<(usize, usize)> = BTreeSet::new();
    const HIGH_DEGREE_SAMPLE: usize = 16;

    while active.len() > 1 {
        candidate_pairs.clear();

        // Tier 1: 非候補変数（消去対象となり得る共有変数）を共有する隣接対を収集する。
        for nodes in non_cand_adj.values() {
            if nodes.len() < 2 {
                continue;
            }
            if nodes.len() <= 24 {
                let ids: Vec<usize> = nodes.iter().copied().collect();
                for a in 0..ids.len() {
                    for b in (a + 1)..ids.len() {
                        candidate_pairs.insert((ids[a], ids[b]));
                    }
                }
            } else {
                let mut ranked: Vec<(usize, usize)> = nodes
                    .iter()
                    .map(|&nid| (active[&nid].1.len(), nid))
                    .collect();
                ranked.sort_unstable();
                let take = ranked.len().min(HIGH_DEGREE_SAMPLE);
                for a in 0..take {
                    for b in (a + 1)..take {
                        let (x, y) = if ranked[a].1 < ranked[b].1 {
                            (ranked[a].1, ranked[b].1)
                        } else {
                            (ranked[b].1, ranked[a].1)
                        };
                        candidate_pairs.insert((x, y));
                    }
                }
            }
        }

        // Tier 2: 非候補共有変数が無い場合（残存するのは候補変数のみ／非連結成分）は、
        // 最小次数ノード群から決定論的に対を選ぶ。
        if candidate_pairs.is_empty() {
            let mut ranked: Vec<(usize, usize, usize)> = active
                .iter()
                .map(|(&nid, (_, vs, h))| (vs.len(), *h, nid))
                .collect();
            ranked.sort_unstable();
            let take = ranked.len().min(HIGH_DEGREE_SAMPLE);
            for a in 0..take {
                for b in (a + 1)..take {
                    let (x, y) = if ranked[a].2 < ranked[b].2 {
                        (ranked[a].2, ranked[b].2)
                    } else {
                        (ranked[b].2, ranked[a].2)
                    };
                    candidate_pairs.insert((x, y));
                }
            }
        }

        let mut best_pair = (0usize, 0usize);
        let mut best_score = (usize::MAX, usize::MAX, usize::MAX);
        for &(ia, ib) in &candidate_pairs {
            let (_, ref va, ha) = active[&ia];
            let (_, ref vb, hb) = active[&ib];
            let mut remaining_count = 0usize;
            let mut elim_count = 0usize;
            let mut shared_count = 0usize;
            for &v in va {
                let in_b = vb.contains(&v);
                if in_b {
                    shared_count += 1;
                }
                let in_pair = 1 + usize::from(in_b);
                if !candidate_vars.contains(&v)
                    && var_count.get(&v).copied().unwrap_or(0) == in_pair
                {
                    elim_count += 1;
                } else {
                    remaining_count += 1;
                }
            }
            for &v in vb {
                if va.contains(&v) {
                    continue;
                }
                if !candidate_vars.contains(&v) && var_count.get(&v).copied().unwrap_or(0) == 1 {
                    elim_count += 1;
                } else {
                    remaining_count += 1;
                }
            }
            // 合併後残存変数数を最小化し、同率時は消去可能数・共有数を優先、さらに低い木高さを選ぶ。
            let score = (
                remaining_count,
                usize::MAX - elim_count - shared_count,
                ha.max(hb),
            );
            if score < best_score {
                best_score = score;
                best_pair = (ia, ib);
            }
        }

        let (ia, ib) = best_pair;
        let (left_node, left_vars, left_h) = active.remove(&ia).expect("ia present");
        let (right_node, right_vars, right_h) = active.remove(&ib).expect("ib present");

        // 消去・公開変数を O(|V_a| + |V_b|) で確定し、var_count / non_cand_adj を増分更新する。
        let merged_id = next_id;
        next_id += 1;

        for &v in &left_vars {
            if let Some(c) = var_count.get_mut(&v) {
                *c -= 1;
            }
            if let Some(set) = non_cand_adj.get_mut(&v) {
                set.remove(&ia);
            }
        }
        for &v in &right_vars {
            if let Some(c) = var_count.get_mut(&v) {
                *c -= 1;
            }
            if let Some(set) = non_cand_adj.get_mut(&v) {
                set.remove(&ib);
            }
        }

        let mut elim = Vec::new();
        let mut public_set = BTreeSet::new();
        for v in left_vars.union(&right_vars).copied() {
            let outside_cnt = var_count.get(&v).copied().unwrap_or(0);
            if outside_cnt == 0 && !candidate_vars.contains(&v) {
                elim.push(v);
                var_count.remove(&v);
                non_cand_adj.remove(&v);
            } else {
                public_set.insert(v);
            }
        }
        for &v in &public_set {
            *var_count.entry(v).or_insert(0) += 1;
            if !candidate_vars.contains(&v) {
                non_cand_adj.entry(v).or_default().insert(merged_id);
            }
        }

        let public_vars: Vec<usize> = public_set.iter().copied().collect();
        let merged_node = AriadneMergeNode::Merge {
            id: format!("merge_{step}"),
            children: vec![left_node, right_node],
            eliminated_vars: elim,
            public_vars,
        };
        active.insert(
            merged_id,
            (merged_node, public_set, left_h.max(right_h) + 1),
        );
        step += 1;
    }
    active.into_values().next().expect("non-empty active").0
}

trait BTreeDrainCompat<T> {
    fn drain_first_compat(&mut self) -> Vec<T>;
}

impl<T: Clone> BTreeDrainCompat<T> for BTreeSet<T> {
    fn drain_first_compat(&mut self) -> Vec<T> {
        let out: Vec<T> = self.iter().cloned().collect();
        self.clear();
        out
    }
}

/// 既に局所消去済みの葉要約族から、指定された合成木に沿って中間消去合成を実行する。
pub fn synthesize_ariadne_with_tree<C: FieldCoeff>(
    leaf_summaries: Vec<AriadneLocalSummary<C>>,
    tree: AriadneMergeNode,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<AriadneTreeResult<C>, AlgebraError> {
    let mut merge_summaries = Vec::new();
    let (root_summary, depth) =
        eval_merge_node(&tree, &leaf_summaries, &mut merge_summaries, zero, limits)?;
    Ok(AriadneTreeResult {
        tree,
        leaf_summaries,
        merge_summaries,
        root_vars: root_summary.public_vars,
        root_equations: root_summary.public_equations,
        root_inconsistent: root_summary.public_inconsistent,
        root_inconsistency_cert: root_summary.inconsistency_cert,
        tree_depth: depth,
    })
}

fn eval_merge_node<C: FieldCoeff>(
    node: &AriadneMergeNode,
    leaves: &[AriadneLocalSummary<C>],
    merge_out: &mut Vec<AriadneLocalSummary<C>>,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<(AriadneLocalSummary<C>, usize), AlgebraError> {
    match node {
        AriadneMergeNode::Leaf(idx) => {
            let leaf = leaves
                .get(*idx)
                .cloned()
                .ok_or_else(|| AlgebraError::OutOfScope {
                    detail: format!(
                        "ariadne merge leaf index {idx} out of bounds (leaves len = {})",
                        leaves.len()
                    ),
                })?;
            Ok((leaf, 1))
        }
        AriadneMergeNode::Merge {
            id,
            children,
            eliminated_vars,
            public_vars,
        } => {
            crate::control::check_cancelled("ariadne_merge_node")?;
            let mut child_res = Vec::with_capacity(children.len());
            let mut max_d = 0usize;
            for ch in children {
                let (s, d) = eval_merge_node(ch, leaves, merge_out, zero, limits)?;
                max_d = max_d.max(d);
                child_res.push(s);
            }
            let summary = synthesize_merge_children(
                id,
                &child_res,
                eliminated_vars,
                public_vars,
                zero,
                limits,
            )?;
            merge_out.push(summary.clone());
            Ok((summary, max_d + 1))
        }
    }
}

/// 複数の子要約をまとめて 1 つの中間要約に合成する（DAG キャッシュ単位としても利用可）。
pub fn synthesize_merge_children<C: FieldCoeff>(
    merge_id: &str,
    child_summaries: &[AriadneLocalSummary<C>],
    eliminated_vars: &[usize],
    public_vars: &[usize],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<AriadneLocalSummary<C>, AlgebraError> {
    let mut union_vars: BTreeSet<usize> = BTreeSet::new();
    for v in eliminated_vars.iter().chain(public_vars.iter()) {
        union_vars.insert(*v);
    }
    for cs in child_summaries {
        for v in &cs.public_vars {
            union_vars.insert(*v);
        }
    }
    let all_vars: Vec<usize> = union_vars.into_iter().collect();
    let var_pos: BTreeMap<usize, usize> =
        all_vars.iter().enumerate().map(|(i, &v)| (v, i)).collect();

    let mut combined_eqs = Vec::new();
    let mut child_inconsistent = false;
    for cs in child_summaries {
        if cs.public_inconsistent {
            child_inconsistent = true;
            continue;
        }
        for (row, rhs) in &cs.public_equations {
            let mut mapped = vec![zero.zero_like(); all_vars.len()];
            for (&gv, coeff) in cs.public_vars.iter().zip(row) {
                if !coeff.coeff_is_zero() {
                    let pos = var_pos[&gv];
                    mapped[pos] = mapped[pos].add_ref(coeff);
                }
            }
            combined_eqs.push((mapped, rhs.clone()));
        }
    }

    if child_inconsistent {
        let mut x_sorted = eliminated_vars.to_vec();
        x_sorted.sort_unstable();
        x_sorted.dedup();
        let mut z_sorted = public_vars.to_vec();
        z_sorted.sort_unstable();
        z_sorted.dedup();
        let n_x = x_sorted.len();
        let n_z = z_sorted.len();
        return Ok(AriadneLocalSummary {
            patch_id: merge_id.to_owned(),
            internal_vars: x_sorted,
            public_vars: z_sorted,
            public_equations: Vec::new(),
            public_inconsistent: true,
            inconsistency_cert: Some(vec![zero.one_like()]),
            rec_const: vec![zero.zero_like(); n_x],
            rec_from_z: vec![vec![zero.zero_like(); n_z]; n_x],
            internal_kernel_basis: Vec::new(),
            section_verified: true,
        });
    }

    let input = AriadnePatchInput {
        patch_id: merge_id.to_owned(),
        var_indices: all_vars,
        equations: combined_eqs,
    };
    eliminate_local_patch(&input, eliminated_vars, public_vars, zero, limits)
}

/// 根変数への割当から大域全変数の値をトップダウン復元 $\mathrm{rec}_{\text{tree}}$ で計算する（再消去なし）。
pub fn recover_global_solution<C: RingCoeff>(
    tree_res: &AriadneTreeResult<C>,
    num_total_vars: usize,
    root_assignment: &[C],
    zero: &C,
) -> Result<Vec<C>, AlgebraError> {
    if root_assignment.len() != tree_res.root_vars.len() {
        return Err(AlgebraError::ArityMismatch {
            expected: tree_res.root_vars.len(),
            actual: root_assignment.len(),
        });
    }
    let mut values = vec![zero.zero_like(); num_total_vars];
    for (&gv, val) in tree_res.root_vars.iter().zip(root_assignment) {
        if gv < num_total_vars {
            values[gv] = val.clone();
        }
    }
    for summary in tree_res.merge_summaries.iter().rev() {
        apply_rec_summary(summary, false, &mut values, zero);
    }
    for summary in &tree_res.leaf_summaries {
        apply_rec_summary(summary, false, &mut values, zero);
    }
    Ok(values)
}

/// 根の核基底から大域核基底全体（合成された公開核リフト + 各葉/中間ノード内部核 $N_i$）を復元する。
pub fn recover_global_kernel_basis<C: RingCoeff>(
    tree_res: &AriadneTreeResult<C>,
    num_total_vars: usize,
    root_kernel_basis: &[Vec<C>],
    zero: &C,
) -> Result<Vec<Vec<C>>, AlgebraError> {
    let mut full_basis = Vec::new();
    for rk in root_kernel_basis {
        if rk.len() != tree_res.root_vars.len() {
            return Err(AlgebraError::ArityMismatch {
                expected: tree_res.root_vars.len(),
                actual: rk.len(),
            });
        }
        let mut values = vec![zero.zero_like(); num_total_vars];
        for (&gv, val) in tree_res.root_vars.iter().zip(rk) {
            if gv < num_total_vars {
                values[gv] = val.clone();
            }
        }
        for summary in tree_res.merge_summaries.iter().rev() {
            apply_rec_summary(summary, true, &mut values, zero);
        }
        for summary in &tree_res.leaf_summaries {
            apply_rec_summary(summary, true, &mut values, zero);
        }
        full_basis.push(values);
    }

    // 各内部頂点と各葉の内部核 N_i を木の下向きに同次復元で埋め込む。
    for (idx, summary) in tree_res.merge_summaries.iter().enumerate().rev() {
        for k_vec in &summary.internal_kernel_basis {
            let mut values = vec![zero.zero_like(); num_total_vars];
            for (&gv, kv) in summary.internal_vars.iter().zip(k_vec) {
                if gv < num_total_vars {
                    values[gv] = kv.clone();
                }
            }
            for earlier in tree_res.merge_summaries[..idx].iter().rev() {
                apply_rec_summary(earlier, true, &mut values, zero);
            }
            for leaf in &tree_res.leaf_summaries {
                apply_rec_summary(leaf, true, &mut values, zero);
            }
            full_basis.push(values);
        }
    }
    for leaf in &tree_res.leaf_summaries {
        for k_vec in &leaf.internal_kernel_basis {
            let mut values = vec![zero.zero_like(); num_total_vars];
            for (&gv, kv) in leaf.internal_vars.iter().zip(k_vec) {
                if gv < num_total_vars {
                    values[gv] = kv.clone();
                }
            }
            full_basis.push(values);
        }
    }
    let mut covered: BTreeSet<usize> = tree_res.root_vars.iter().copied().collect();
    for s in &tree_res.merge_summaries {
        covered.extend(s.internal_vars.iter().copied());
    }
    for s in &tree_res.leaf_summaries {
        covered.extend(s.internal_vars.iter().copied());
    }
    let one = zero.one_like();
    for v in 0..num_total_vars {
        if !covered.contains(&v) {
            let mut unit = vec![zero.zero_like(); num_total_vars];
            unit[v] = one.clone();
            full_basis.push(unit);
        }
    }
    Ok(full_basis)
}

fn apply_rec_summary<C: RingCoeff>(
    summary: &AriadneLocalSummary<C>,
    homogeneous: bool,
    values: &mut [C],
    zero: &C,
) {
    let n_vars = values.len();
    for (xi, &gx) in summary.internal_vars.iter().enumerate() {
        if gx >= n_vars {
            continue;
        }
        let mut acc = if homogeneous {
            zero.zero_like()
        } else {
            summary.rec_const[xi].clone()
        };
        for (zi, &gz) in summary.public_vars.iter().enumerate() {
            if gz < n_vars
                && !summary.rec_from_z[xi][zi].coeff_is_zero()
                && !values[gz].coeff_is_zero()
            {
                acc = acc.add_ref(&summary.rec_from_z[xi][zi].mul_ref(&values[gz]));
            }
        }
        values[gx] = acc;
    }
}

/// 復元した大域解が全元のパッチ方程式を厳密に満たすことを独立検算する。
pub fn verify_ariadne_global_solution<C: RingCoeff>(
    patches: &[AriadnePatchInput<C>],
    sol: &[C],
    zero: &C,
) -> bool {
    for patch in patches {
        for (row, rhs) in &patch.equations {
            if row.len() != patch.var_indices.len() {
                return false;
            }
            let mut lhs = zero.zero_like();
            for (&gv, c) in patch.var_indices.iter().zip(row) {
                let Some(v) = sol.get(gv) else {
                    return false;
                };
                lhs = lhs.add_ref(&c.mul_ref(v));
            }
            if lhs != *rhs {
                return false;
            }
        }
    }
    true
}

// =========================================================================
// 双対不能証拠ハイパーグラフ H_o と極小修復可能範囲分類（定理 11.8）
// =========================================================================

/// 双対不能証拠 $\lambda \in \mathsf O^*$（$E_\lambda = \{e \in \mathsf E : \lambda B_e \neq 0\}$）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AriadneDualObstruction<C: RingCoeff> {
    pub functional: Vec<C>,
    pub support_edges: Vec<usize>,
    pub rhs_pairing: C,
    pub verified: bool,
}

/// 許容候補範囲 $S \subseteq \mathsf E$ に対する修復可能解。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AriadneScopeSolution<C: RingCoeff> {
    pub scope_edges: Vec<usize>,
    pub root_assignment: Vec<C>,
    pub global_solution: Vec<C>,
    pub reeval_verified: bool,
}

/// 定理11.8 に基づく全極小修復可能範囲と双対不能証拠ハイパーグラフ分類。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AriadneDualClassification<C: RingCoeff> {
    pub globally_infeasible: bool,
    pub minimal_scopes: Vec<AriadneScopeSolution<C>>,
    pub obstruction_hyperedges: Vec<AriadneDualObstruction<C>>,
    pub cokernel_dim: usize,
    pub verified: bool,
}

/// 指定範囲 $S$ の可否判定結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScopeFeasibility<C: FieldCoeff> {
    Feasible {
        root_assignment: Vec<C>,
    },
    Infeasible {
        obstruction: AriadneDualObstruction<C>,
    },
}

/// `tree_res.root_equations` を固定順 `candidate_edge_vars` に整列した $(B_{\mathrm{root}}, o_{\mathrm{root}})$ を構築する。
pub fn align_root_system<C: RingCoeff>(
    tree_res: &AriadneTreeResult<C>,
    candidate_edge_vars: &[usize],
    zero: &C,
) -> Result<(Vec<Vec<C>>, Vec<C>), AlgebraError> {
    let k = candidate_edge_vars.len();
    let edge_pos: BTreeMap<usize, usize> = candidate_edge_vars
        .iter()
        .enumerate()
        .map(|(i, &gv)| (gv, i))
        .collect();
    if tree_res.root_inconsistent {
        return Ok((vec![vec![zero.zero_like(); k]], vec![zero.one_like()]));
    }
    let mut b_mat = Vec::with_capacity(tree_res.root_equations.len());
    let mut o_vec = Vec::with_capacity(tree_res.root_equations.len());
    for (row, rhs) in &tree_res.root_equations {
        let mut aligned = vec![zero.zero_like(); k];
        for (&gv, coeff) in tree_res.root_vars.iter().zip(row) {
            if !coeff.coeff_is_zero() {
                let Some(&idx) = edge_pos.get(&gv) else {
                    return Err(AlgebraError::OutOfScope {
                        detail: format!(
                            "uneliminated root variable {gv} is not in candidate_edge_vars"
                        ),
                    });
                };
                aligned[idx] = aligned[idx].add_ref(coeff);
            }
        }
        b_mat.push(aligned);
        o_vec.push(rhs.clone());
    }
    Ok((b_mat, o_vec))
}

fn eval_scope_with_aligned<C: FieldCoeff>(
    b_mat: &[Vec<C>],
    o_vec: &[C],
    k_edges: usize,
    scope_edges: &[usize],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<ScopeFeasibility<C>, AlgebraError> {
    let m_r = b_mat.len();
    if m_r == 0 {
        return Ok(ScopeFeasibility::Feasible {
            root_assignment: vec![zero.zero_like(); k_edges],
        });
    }
    let scope_sorted: Vec<usize> = {
        let mut s = scope_edges.to_vec();
        s.sort_unstable();
        s.dedup();
        s
    };
    let s_len = scope_sorted.len();
    let mut b_sub = vec![vec![zero.zero_like(); s_len]; m_r];
    for (ri, b_row) in b_mat.iter().enumerate() {
        for (si, &e_idx) in scope_sorted.iter().enumerate() {
            if e_idx >= k_edges {
                return Err(AlgebraError::ArityMismatch {
                    expected: k_edges,
                    actual: e_idx + 1,
                });
            }
            b_sub[ri][si] = b_row[e_idx].clone();
        }
    }
    let (u_mat, e_mat, pivots) = rref_with_row_ops(&b_sub, s_len, zero, limits)?;
    let rank = pivots.len();
    for e_row in e_mat.iter().take(m_r).skip(rank) {
        let mut pair = zero.zero_like();
        for (j, coeff) in e_row.iter().enumerate() {
            if !coeff.coeff_is_zero() && !o_vec[j].coeff_is_zero() {
                pair = pair.add_ref(&coeff.mul_ref(&o_vec[j]));
                limits.check_coeff(&pair, "ariadne dual rhs pairing")?;
            }
        }
        if !pair.coeff_is_zero() {
            let inv = pair.coeff_inv().expect("nonzero rhs pairing");
            let functional: Vec<C> = e_row.iter().map(|c| c.mul_ref(&inv)).collect();
            let mut support_edges = Vec::new();
            for e_idx in 0..k_edges {
                let mut eb = zero.zero_like();
                for (f_j, b_row) in functional.iter().zip(b_mat) {
                    if !f_j.coeff_is_zero() && !b_row[e_idx].coeff_is_zero() {
                        eb = eb.add_ref(&f_j.mul_ref(&b_row[e_idx]));
                        limits.check_coeff(&eb, "ariadne dual edge pairing")?;
                    }
                }
                if !eb.coeff_is_zero() {
                    support_edges.push(e_idx);
                }
            }
            let verified = verify_dual_obstruction(b_mat, o_vec, &functional, &support_edges, zero);
            return Ok(ScopeFeasibility::Infeasible {
                obstruction: AriadneDualObstruction {
                    functional,
                    support_edges,
                    rhs_pairing: zero.one_like(),
                    verified,
                },
            });
        }
    }

    let mut y_full = vec![zero.zero_like(); k_edges];
    for (r_idx, &s_col) in pivots.iter().enumerate() {
        let mut val = zero.zero_like();
        for (j, coeff) in e_mat[r_idx].iter().enumerate() {
            if !coeff.coeff_is_zero() && !o_vec[j].coeff_is_zero() {
                val = val.add_ref(&coeff.mul_ref(&o_vec[j]));
                limits.check_coeff(&val, "ariadne scope solution")?;
            }
        }
        // pivots は (U の先頭単位置) ゆえ自由列 0 の特解がそのまま得られる
        let _ = u_mat[r_idx][s_col].clone();
        y_full[scope_sorted[s_col]] = val;
    }
    Ok(ScopeFeasibility::Feasible {
        root_assignment: y_full,
    })
}

fn verify_dual_obstruction<C: RingCoeff>(
    b_mat: &[Vec<C>],
    o_vec: &[C],
    functional: &[C],
    support_edges: &[usize],
    zero: &C,
) -> bool {
    if functional.len() != o_vec.len() {
        return false;
    }
    let mut rhs_pair = zero.zero_like();
    for (f_j, o_j) in functional.iter().zip(o_vec) {
        rhs_pair = rhs_pair.add_ref(&f_j.mul_ref(o_j));
    }
    if rhs_pair != zero.one_like() {
        return false;
    }
    let sup_set: BTreeSet<usize> = support_edges.iter().copied().collect();
    let k_edges = b_mat.first().map_or(0, Vec::len);
    let mut e_idx = 0usize;
    while e_idx < k_edges {
        let mut eb = zero.zero_like();
        for (f_j, b_row) in functional.iter().zip(b_mat) {
            eb = eb.add_ref(&f_j.mul_ref(&b_row[e_idx]));
        }
        if eb.coeff_is_zero() == sup_set.contains(&e_idx) {
            return false;
        }
        e_idx += 1;
    }
    true
}

/// `tree_res` における単一許容候補範囲 $S \subseteq \mathsf E$ の可否と双対不能証拠を計算する。
pub fn evaluate_scope_feasibility<C: FieldCoeff>(
    tree_res: &AriadneTreeResult<C>,
    candidate_edge_vars: &[usize],
    scope_edges: &[usize],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<ScopeFeasibility<C>, AlgebraError> {
    let (b_mat, o_vec) = align_root_system(tree_res, candidate_edge_vars, zero)?;
    eval_scope_with_aligned(
        &b_mat,
        &o_vec,
        candidate_edge_vars.len(),
        scope_edges,
        zero,
        limits,
    )
}

/// 定理11.8 により全包含極小修復可能範囲と双対不能証拠ハイパーグラフを厳密算出する。
pub fn compute_dual_minimal_scopes<C: FieldCoeff>(
    patches: &[AriadnePatchInput<C>],
    tree_res: &AriadneTreeResult<C>,
    candidate_edge_vars: &[usize],
    num_total_vars: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<AriadneDualClassification<C>, AlgebraError> {
    crate::control::check_cancelled("ariadne_dual_minimal_scopes")?;
    let (b_mat, o_vec) = align_root_system(tree_res, candidate_edge_vars, zero)?;
    let k_edges = candidate_edge_vars.len();
    let m_r = b_mat.len();
    let universe: Vec<String> = (0..k_edges).map(|i| format!("e_{i}")).collect();
    let name_to_idx: BTreeMap<String, usize> = universe
        .iter()
        .enumerate()
        .map(|(i, s)| (s.clone(), i))
        .collect();

    let mut obs_list: Vec<AriadneDualObstruction<C>> = Vec::new();
    let mut seen_hyperedges: BTreeSet<Vec<usize>> = BTreeSet::new();
    let mut feasible_cache: BTreeMap<Vec<usize>, Vec<C>> = BTreeMap::new();
    let mut total_steps = 0usize;
    let mut hs_steps_used = 0usize;

    loop {
        crate::control::check_cancelled("ariadne_dual_hitting_loop")?;
        total_steps += 1;
        if total_steps > limits.max_hitting_set_steps.max(1) {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_hitting_set_steps".to_owned(),
                limit: limits.max_hitting_set_steps as u64,
                observed: total_steps as u64,
                detail: "Ariadne dual hitting-set refinement exceeded step limit".to_owned(),
            });
        }
        let remaining_hs = limits.max_hitting_set_steps.saturating_sub(hs_steps_used);
        if remaining_hs == 0 {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_hitting_set_steps".to_owned(),
                limit: limits.max_hitting_set_steps as u64,
                observed: hs_steps_used.saturating_add(1) as u64,
                detail: "Ariadne dual cumulative hitting-set budget exhausted".to_owned(),
            });
        }

        let hyperedges: Vec<Vec<String>> = obs_list
            .iter()
            .map(|ob| {
                ob.support_edges
                    .iter()
                    .map(|&i| universe[i].clone())
                    .collect()
            })
            .collect();
        let hs_out = enumerate_minimal_hitting_sets(&HittingSetInput {
            universe: universe.clone(),
            hyperedges,
            weights: None,
            max_steps: remaining_hs,
            max_results: limits.max_hitting_set_results,
        })
        .map_err(|e| match e {
            AlgebraError::ResourceLimitExceeded {
                ref limit_name,
                observed,
                detail,
                ..
            } if limit_name == "max_hitting_set_steps" => AlgebraError::ResourceLimitExceeded {
                limit_name: limit_name.clone(),
                limit: limits.max_hitting_set_steps as u64,
                observed: hs_steps_used.saturating_add(observed as usize) as u64,
                detail,
            },
            other => other,
        })?;

        let candidate_sets = match hs_out {
            HittingSetOutcome::EmptyHyperedge { .. } => {
                return Ok(AriadneDualClassification {
                    globally_infeasible: true,
                    minimal_scopes: Vec::new(),
                    obstruction_hyperedges: obs_list,
                    cokernel_dim: m_r,
                    verified: true,
                });
            }
            HittingSetOutcome::Enumerated {
                minimal_sets,
                steps_used,
                ..
            } => {
                hs_steps_used = hs_steps_used.saturating_add(steps_used);
                minimal_sets
            }
        };

        let pre_existing_count = obs_list.len();
        let mut added_new_obs = 0usize;
        let mut resolved_scopes: Vec<(Vec<usize>, Vec<C>)> =
            Vec::with_capacity(candidate_sets.len());
        for set_names in candidate_sets {
            crate::control::check_cancelled("ariadne_dual_eval_candidates")?;
            let mut scope_edges: Vec<usize> = set_names.iter().map(|s| name_to_idx[s]).collect();
            scope_edges.sort_unstable();
            if let Some(root_y) = feasible_cache.get(&scope_edges) {
                resolved_scopes.push((scope_edges, root_y.clone()));
                continue;
            }
            match eval_scope_with_aligned(&b_mat, &o_vec, k_edges, &scope_edges, zero, limits)? {
                ScopeFeasibility::Feasible { root_assignment } => {
                    feasible_cache.insert(scope_edges.clone(), root_assignment.clone());
                    resolved_scopes.push((scope_edges, root_assignment));
                }
                ScopeFeasibility::Infeasible { obstruction } => {
                    if !obstruction.verified {
                        return Err(AlgebraError::OutOfScope {
                            detail: "Ariadne dual functional failed internal verification"
                                .to_owned(),
                        });
                    }
                    if seen_hyperedges.insert(obstruction.support_edges.clone()) {
                        obs_list.push(obstruction);
                        added_new_obs += 1;
                        if added_new_obs >= 8 {
                            break;
                        }
                    } else if obs_list[..pre_existing_count]
                        .iter()
                        .any(|o| o.support_edges == obstruction.support_edges)
                    {
                        return Err(AlgebraError::OutOfScope {
                            detail: "duplicate pre-existing dual obstruction hyperedge during hitting-set refinement".to_owned(),
                        });
                    }
                }
            }
        }

        if added_new_obs == 0 {
            resolved_scopes.sort_by(|a, b| a.0.len().cmp(&b.0.len()).then_with(|| a.0.cmp(&b.0)));
            let mut minimal_scopes = Vec::with_capacity(resolved_scopes.len());
            let mut all_ok = true;
            for (scope_edges, root_y) in resolved_scopes {
                crate::control::check_cancelled("ariadne_dual_resolve_scopes")?;
                let mut root_assignment = vec![zero.zero_like(); tree_res.root_vars.len()];
                for (r_idx, &gv) in tree_res.root_vars.iter().enumerate() {
                    if let Some(e_pos) = candidate_edge_vars.iter().position(|&ev| ev == gv) {
                        root_assignment[r_idx] = root_y[e_pos].clone();
                    }
                }
                let global_solution =
                    recover_global_solution(tree_res, num_total_vars, &root_assignment, zero)?;
                let reeval_verified =
                    verify_ariadne_global_solution(patches, &global_solution, zero);
                if !reeval_verified {
                    all_ok = false;
                }
                minimal_scopes.push(AriadneScopeSolution {
                    scope_edges,
                    root_assignment: root_y,
                    global_solution,
                    reeval_verified,
                });
            }
            let obs_ok = obs_list.iter().all(|o| o.verified);
            return Ok(AriadneDualClassification {
                globally_infeasible: false,
                minimal_scopes,
                obstruction_hyperedges: obs_list,
                cokernel_dim: m_r,
                verified: all_ok && obs_ok,
            });
        }
    }
}
