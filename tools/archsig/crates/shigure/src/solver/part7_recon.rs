//! SHIGURE 第VII部 第22・23章（定理 22.2 / 22.5・定理 23.2）：
//! 1. 局所観測表の整合族からの大域モデル・全射（非可逆射を含む）・双方向比較同型の復元
//! 2. 実効体（$\mathbb{Q}$ / $\mathbb{F}_p$）上の有限行列修復族における特解・核基底・
//!    再同定 groupoid（$C_S^0$ 作用 $h \mapsto h + d^0 b$・$\ker d^0$・本質解商・不能証人 $\psi$）の算出と独立検算。

use crate::algebra::artin::{AffineSolutionField, solve_affine_field};
use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::RingCoeff;
use crate::algebra::syzygy::FieldCoeff;
use archsig_common::canonical::{Json, JsonObject};
use std::collections::{BTreeMap, BTreeSet};

// =========================================================================
// 1. 局所観測表からの大域モデル・全射・双方向比較同型復元（定理 22.2 / 22.5・定理 23.2）
// =========================================================================

/// 有限担体モデル（局所表から組み立てた 1 つのモデル）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteCarrierModel {
    pub id: String,
    /// 有限担体の要素名（正規ソート済み）。
    pub carrier: Vec<String>,
    /// 単項（部分/全域）操作表：`op_name -> (elem_idx -> Option<target_idx>)`。
    pub unary_ops: BTreeMap<String, Vec<Option<usize>>>,
    /// 単項関係表：`rel_name -> BTreeSet<elem_idx>`。
    pub unary_rels: BTreeMap<String, BTreeSet<usize>>,
    /// 選択証人（存在する場合）。
    pub witness_elem: Option<usize>,
}

/// 1 つの局所観測表断片。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalTableFragment {
    pub fragment_id: String,
    pub observed_elems: Vec<String>,
    pub op_entries: BTreeMap<(String, String), String>,
    pub rel_entries: BTreeMap<(String, String), bool>,
}

/// 局所表再構成の結果（定理 22.2）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalTableReconstructionResult {
    pub consistent: bool,
    pub total_defined: bool,
    pub conflicts: Vec<String>,
    pub missing_entries: Vec<String>,
    pub model: Option<FiniteCarrierModel>,
}

/// 2 モデル間の射（非可逆射を含む）と双方向比較同型の一覧。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MorphismEnumerationResult {
    pub all_morphisms: Vec<Vec<usize>>,
    pub non_invertible_morphism_count: usize,
    pub comparison_isomorphisms: Vec<Vec<usize>>,
    pub rejected_one_way_bijections: usize,
    pub verified: bool,
}

impl MorphismEnumerationResult {
    pub fn to_json(&self, src_carrier: &[String], dst_carrier: &[String]) -> Json {
        let fmt_map = |m: &[usize]| -> Json {
            let mut obj = JsonObject::new();
            for (i, &j) in m.iter().enumerate() {
                obj.insert(src_carrier[i].clone(), Json::str(&dst_carrier[j]));
            }
            Json::Obj(obj)
        };
        Json::Obj(JsonObject::from([
            ("theorem".into(), Json::str("SHIGURE_Thm_22.2_23.2")),
            (
                "all_morphism_count".into(),
                Json::Nat(self.all_morphisms.len() as u64),
            ),
            (
                "non_invertible_morphism_count".into(),
                Json::Nat(self.non_invertible_morphism_count as u64),
            ),
            (
                "comparison_isomorphism_count".into(),
                Json::Nat(self.comparison_isomorphisms.len() as u64),
            ),
            (
                "rejected_one_way_bijections".into(),
                Json::Nat(self.rejected_one_way_bijections as u64),
            ),
            (
                "all_morphisms".into(),
                Json::Arr(self.all_morphisms.iter().map(|m| fmt_map(m)).collect()),
            ),
            (
                "comparison_isomorphisms".into(),
                Json::Arr(
                    self.comparison_isomorphisms
                        .iter()
                        .map(|m| fmt_map(m))
                        .collect(),
                ),
            ),
            ("verified".into(), Json::Bool(self.verified)),
        ]))
    }
}

/// 大域モデルの事前存在を仮定せず、局所表断片の整合族から大域有限モデルを再構成する（定理 22.2）。
pub fn reconstruct_model_from_local_tables(
    model_id: &str,
    required_ops: &[String],
    required_rels: &[String],
    fragments: &[LocalTableFragment],
) -> LocalTableReconstructionResult {
    let mut elems: BTreeSet<String> = BTreeSet::new();
    for frag in fragments {
        for e in &frag.observed_elems {
            elems.insert(e.clone());
        }
        for ((_, src), dst) in &frag.op_entries {
            elems.insert(src.clone());
            elems.insert(dst.clone());
        }
        for (_, elem) in frag.rel_entries.keys() {
            elems.insert(elem.clone());
        }
    }
    let carrier: Vec<String> = elems.into_iter().collect();
    let idx_of: BTreeMap<&str, usize> = carrier
        .iter()
        .enumerate()
        .map(|(i, e)| (e.as_str(), i))
        .collect();

    let mut conflicts = Vec::new();
    let mut op_tables: BTreeMap<String, Vec<Option<usize>>> = BTreeMap::new();
    for op in required_ops {
        op_tables.insert(op.clone(), vec![None; carrier.len()]);
    }
    let mut rel_tables: BTreeMap<String, Vec<Option<bool>>> = BTreeMap::new();
    for r in required_rels {
        rel_tables.insert(r.clone(), vec![None; carrier.len()]);
    }

    for frag in fragments {
        for ((op, src), dst) in &frag.op_entries {
            let tbl = op_tables
                .entry(op.clone())
                .or_insert_with(|| vec![None; carrier.len()]);
            let si = idx_of[src.as_str()];
            let di = idx_of[dst.as_str()];
            match tbl[si] {
                None => tbl[si] = Some(di),
                Some(prev) if prev == di => {}
                Some(prev) => conflicts.push(format!(
                    "overlap conflict on op `{op}({src})`: `{}` vs `{dst}` (fragment `{}`)",
                    carrier[prev], frag.fragment_id
                )),
            }
        }
        for ((rel, elem), &val) in &frag.rel_entries {
            let tbl = rel_tables
                .entry(rel.clone())
                .or_insert_with(|| vec![None; carrier.len()]);
            let ei = idx_of[elem.as_str()];
            match tbl[ei] {
                None => tbl[ei] = Some(val),
                Some(prev) if prev == val => {}
                Some(prev) => conflicts.push(format!(
                    "overlap conflict on rel `{rel}({elem})`: `{prev}` vs `{val}` (fragment `{}`)",
                    frag.fragment_id
                )),
            }
        }
    }

    let mut missing_entries = Vec::new();
    for op in required_ops {
        if let Some(tbl) = op_tables.get(op) {
            for (i, slot) in tbl.iter().enumerate() {
                if slot.is_none() {
                    missing_entries.push(format!("op:{op}({})", carrier[i]));
                }
            }
        }
    }
    for rel in required_rels {
        if let Some(tbl) = rel_tables.get(rel) {
            for (i, slot) in tbl.iter().enumerate() {
                if slot.is_none() {
                    missing_entries.push(format!("rel:{rel}({})", carrier[i]));
                }
            }
        }
    }

    let consistent = conflicts.is_empty();
    let total_defined = missing_entries.is_empty();
    if !consistent || !total_defined {
        return LocalTableReconstructionResult {
            consistent,
            total_defined,
            conflicts,
            missing_entries,
            model: None,
        };
    }

    let mut unary_rels = BTreeMap::new();
    for (r, tbl) in rel_tables {
        let mut set = BTreeSet::new();
        for (i, v) in tbl.into_iter().enumerate() {
            if v == Some(true) {
                set.insert(i);
            }
        }
        unary_rels.insert(r, set);
    }

    LocalTableReconstructionResult {
        consistent: true,
        total_defined: true,
        conflicts,
        missing_entries,
        model: Some(FiniteCarrierModel {
            id: model_id.to_owned(),
            carrier,
            unary_ops: op_tables,
            unary_rels,
            witness_elem: None,
        }),
    }
}

fn preserves_forward(src: &FiniteCarrierModel, dst: &FiniteCarrierModel, map: &[usize]) -> bool {
    // 選択証人の整合
    match (src.witness_elem, dst.witness_elem) {
        (Some(sw), Some(dw)) if map[sw] != dw => return false,
        (Some(_), None) | (None, Some(_)) => return false,
        _ => {}
    }
    // 全操作の前向き保存（部分操作定義域も含む）
    for (op, s_tbl) in &src.unary_ops {
        let Some(d_tbl) = dst.unary_ops.get(op) else {
            return false;
        };
        for (i, s_res) in s_tbl.iter().enumerate() {
            if let Some(si_dst) = s_res {
                match d_tbl[map[i]] {
                    Some(di_dst) if di_dst == map[*si_dst] => {}
                    _ => return false,
                }
            }
        }
    }
    // 全関係の前向き保存
    for (rel, s_set) in &src.unary_rels {
        let Some(d_set) = dst.unary_rels.get(rel) else {
            return false;
        };
        for &i in s_set {
            if !d_set.contains(&map[i]) {
                return false;
            }
        }
    }
    true
}

fn is_bijection(map: &[usize], dst_len: usize) -> Option<Vec<usize>> {
    if map.len() != dst_len {
        return None;
    }
    let mut inv = vec![usize::MAX; dst_len];
    for (i, &j) in map.iter().enumerate() {
        if j >= dst_len || inv[j] != usize::MAX {
            return None;
        }
        inv[j] = i;
    }
    Some(inv)
}

/// 有限担体モデル $M \to N$ の全射（非可逆射を含む）および双方向比較同型を有限列挙する（定理 23.2）。
/// 探索空間 $|N|^{|M|}$ が `max_maps` を超える場合は `Err` で fail-closed とする。
pub fn enumerate_finite_morphisms_and_isos(
    src: &FiniteCarrierModel,
    dst: &FiniteCarrierModel,
    max_maps: usize,
) -> Result<MorphismEnumerationResult, String> {
    let m = src.carrier.len();
    let n = dst.carrier.len();
    let total_maps = u32::try_from(m)
        .ok()
        .and_then(|exp| (n as u128).checked_pow(exp))
        .unwrap_or(u128::MAX);
    if total_maps > max_maps as u128 {
        return Err(format!(
            "finite carrier morphism enumeration space {n}^{m} exceeds limit {max_maps}"
        ));
    }

    let mut all_morphisms = Vec::new();
    let mut non_invertible_morphism_count = 0usize;
    let mut comparison_isomorphisms = Vec::new();
    let mut rejected_one_way_bijections = 0usize;

    let mut cur = vec![0usize; m];
    let mut finished = m > 0 && n == 0;
    let mut step_counter = 0usize;
    while !finished {
        if step_counter.is_multiple_of(64)
            && crate::control::check_cancelled("part7_recon_enum").is_err()
        {
            return Err("cancelled during finite morphism enumeration".to_owned());
        }
        step_counter += 1;
        if preserves_forward(src, dst, &cur) {
            all_morphisms.push(cur.clone());
            if let Some(inv) = is_bijection(&cur, n) {
                // 双方向保存検査（第 23 章反例: r=∅ → r={0} の片方向全単射を必ず除外）
                if preserves_forward(dst, src, &inv) {
                    comparison_isomorphisms.push(cur.clone());
                } else {
                    rejected_one_way_bijections += 1;
                    non_invertible_morphism_count += 1;
                }
            } else {
                non_invertible_morphism_count += 1;
            }
        }

        // 辞書順インクリメント
        let mut pos = m;
        while pos > 0 {
            pos -= 1;
            if cur[pos] + 1 < n {
                cur[pos] += 1;
                break;
            }
            cur[pos] = 0;
            if pos == 0 {
                finished = true;
            }
        }
        if m == 0 {
            finished = true;
        }
    }

    // 独立検算: 全比較同型が双方向保存＋逆写像合成＝恒等を満たすことを確認
    let verified = all_morphisms.iter().all(|f| preserves_forward(src, dst, f))
        && comparison_isomorphisms.iter().all(|f| {
            let Some(inv) = is_bijection(f, n) else {
                return false;
            };
            preserves_forward(src, dst, f)
                && preserves_forward(dst, src, &inv)
                && (0..m).all(|i| inv[f[i]] == i)
        });

    Ok(MorphismEnumerationResult {
        all_morphisms,
        non_invertible_morphism_count,
        comparison_isomorphisms,
        rejected_one_way_bijections,
        verified,
    })
}

// =========================================================================
// 2. 実効体上の有限行列修復族と再同定 groupoid（定理 23.2 有限行列版）
// =========================================================================

/// 有限行列修復族の再同定 groupoid 証明書（定理 23.2）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReidentificationGroupoidCert {
    pub solvable: bool,
    pub var_names: Vec<String>,
    pub gauge_names: Vec<String>,
    /// 特解 $h_0$（可解時）。
    pub particular: Option<Vec<String>>,
    /// 修復核基底 $\ker D_S = \operatorname{span}(z_i)$。
    pub kernel_basis: Vec<Vec<String>>,
    /// ゲージ自由度空間次元 $\dim C_S^0$。
    pub gauge_space_dim: usize,
    /// ゲージ作用素の核基底 $\ker d^0$（各修復の自己同型群）。
    pub gauge_kernel_basis: Vec<Vec<String>>,
    /// 有効なゲージ軌道基底 $\operatorname{im}(d^0) \cap \ker D_S$（$h \mapsto h + d^0 b$）。
    pub gauge_orbit_basis: Vec<Vec<String>>,
    /// 本質的に異なる設計解の商基底 $\ker D_S / (\operatorname{im}(d^0) \cap \ker D_S)$。
    pub essential_quotient_basis: Vec<Vec<String>>,
    /// 線形不能証明書 $\psi$（$\psi D_S = 0, \psi r(v) = 1$、不能時）。
    pub impossibility_witness_psi: Option<Vec<String>>,
    pub verified: bool,
}

impl ReidentificationGroupoidCert {
    pub fn to_json(&self) -> Json {
        let mat_json = |m: &[Vec<String>]| {
            Json::Arr(
                m.iter()
                    .map(|row| Json::Arr(row.iter().map(Json::str).collect()))
                    .collect(),
            )
        };
        let mut obj = JsonObject::from([
            ("theorem".into(), Json::str("SHIGURE_Thm_23.2_FiniteMatrix")),
            ("solvable".into(), Json::Bool(self.solvable)),
            (
                "var_names".into(),
                Json::Arr(self.var_names.iter().map(Json::str).collect()),
            ),
            (
                "gauge_names".into(),
                Json::Arr(self.gauge_names.iter().map(Json::str).collect()),
            ),
            (
                "solution_dim".into(),
                Json::Nat(self.kernel_basis.len() as u64),
            ),
            ("kernel_basis".into(), mat_json(&self.kernel_basis)),
            (
                "gauge_space_dim".into(),
                Json::Nat(self.gauge_space_dim as u64),
            ),
            (
                "gauge_automorphism_dim".into(),
                Json::Nat(self.gauge_kernel_basis.len() as u64),
            ),
            (
                "gauge_kernel_basis".into(),
                mat_json(&self.gauge_kernel_basis),
            ),
            (
                "gauge_orbit_dim".into(),
                Json::Nat(self.gauge_orbit_basis.len() as u64),
            ),
            (
                "gauge_orbit_basis".into(),
                mat_json(&self.gauge_orbit_basis),
            ),
            (
                "essential_quotient_dim".into(),
                Json::Nat(self.essential_quotient_basis.len() as u64),
            ),
            (
                "essential_quotient_basis".into(),
                mat_json(&self.essential_quotient_basis),
            ),
            ("verified".into(), Json::Bool(self.verified)),
        ]);
        if let Some(p) = &self.particular {
            obj.insert(
                "particular".into(),
                Json::Arr(p.iter().map(Json::str).collect()),
            );
        }
        if let Some(psi) = &self.impossibility_witness_psi {
            obj.insert(
                "impossibility_witness_psi".into(),
                Json::Arr(psi.iter().map(Json::str).collect()),
            );
        }
        Json::Obj(obj)
    }
}

fn mat_mul_field<C: RingCoeff>(a: &[Vec<C>], b: &[Vec<C>], zero: &C) -> Vec<Vec<C>> {
    let m = a.len();
    let k = a.first().map_or(0, Vec::len);
    let n = b.first().map_or(0, Vec::len);
    let mut out = vec![vec![zero.zero_like(); n]; m];
    for i in 0..m {
        for p in 0..k {
            if a[i][p].coeff_is_zero() {
                continue;
            }
            for j in 0..n {
                if !b[p][j].coeff_is_zero() {
                    let prod = a[i][p].mul_ref(&b[p][j]);
                    out[i][j] = out[i][j].add_ref(&prod);
                }
            }
        }
    }
    out
}

fn mat_vec_field<C: RingCoeff>(a: &[Vec<C>], x: &[C], zero: &C) -> Vec<C> {
    let mut out = Vec::with_capacity(a.len());
    for row in a {
        let mut acc = zero.zero_like();
        for (c, v) in row.iter().zip(x) {
            if !c.coeff_is_zero() && !v.coeff_is_zero() {
                acc = acc.add_ref(&c.mul_ref(v));
            }
        }
        out.push(acc);
    }
    out
}

/// ベクトル集合をピボット行還元して一次独立な基底を抽出する（決定論的）。
fn extract_independent_basis<C: FieldCoeff>(vecs: &[Vec<C>], dim: usize) -> Vec<Vec<C>> {
    let mut pivots: Vec<(usize, Vec<C>)> = Vec::new();
    let mut basis: Vec<Vec<C>> = Vec::new();
    for v in vecs {
        let mut w = v.clone();
        for (pcol, prow) in &pivots {
            let factor = w[*pcol].clone();
            if !factor.coeff_is_zero() {
                for j in 0..dim {
                    if !prow[j].coeff_is_zero() {
                        let sub = factor.mul_ref(&prow[j]);
                        w[j] = w[j].sub_ref(&sub);
                    }
                }
            }
        }
        if let Some(pcol) = (0..dim).find(|&j| !w[j].coeff_is_zero()) {
            let inv = w[pcol].coeff_inv().expect("nonzero field coeff");
            let norm: Vec<C> = w.iter().map(|c| c.mul_ref(&inv)).collect();
            pivots.push((pcol, norm));
            basis.push(v.clone());
        }
    }
    basis
}

/// 実効体上の有限行列修復系 $D_S h = r$ および再同定ゲージ作用素 $d^0: C_S^0 \to C_S^1$ に対し、
/// 特解 $h_0$、核基底 $\ker D_S$、ゲージ核 $\ker d^0$、有効ゲージ軌道 $\operatorname{im}(d^0) \cap \ker D_S$、
/// 本質解の商基底 $\ker D_S / (\operatorname{im}(d^0) \cap \ker D_S)$、または不能証人 $\psi$ を計算・独立検算する。
pub fn compute_reidentification_groupoid_field<C: FieldCoeff>(
    var_names: &[String],
    d_s: &[Vec<C>],
    rhs: &[C],
    gauge_names: &[String],
    d0: &[Vec<C>],
    zero: &C,
) -> Result<ReidentificationGroupoidCert, AlgebraError> {
    let n_vars = var_names.len();
    let n_gauge = gauge_names.len();
    crate::control::check_cancelled("part7_groupoid_entry")?;
    if d_s.len() != rhs.len() {
        return Err(AlgebraError::ArityMismatch {
            expected: d_s.len(),
            actual: rhs.len(),
        });
    }
    if n_gauge > 0 && d0.len() != n_vars {
        return Err(AlgebraError::ArityMismatch {
            expected: n_vars,
            actual: d0.len(),
        });
    }
    for row in d0 {
        if row.len() != n_gauge {
            return Err(AlgebraError::ArityMismatch {
                expected: n_gauge,
                actual: row.len(),
            });
        }
    }

    // 1. ゲージ作用素の核 ker(d^0) を計算（修復の自己同型群）
    let zero_d0 = vec![zero.zero_like(); d0.len()];
    let (gauge_ker, gauge_ker_ok) = if n_gauge == 0 {
        (Vec::new(), true)
    } else {
        match solve_affine_field(d0, &zero_d0, n_gauge, zero)? {
            AffineSolutionField::Consistent {
                kernel_basis,
                verified,
                ..
            } => {
                let ok = verified
                    && kernel_basis.iter().all(|a| {
                        mat_vec_field(d0, a, zero)
                            .iter()
                            .all(RingCoeff::coeff_is_zero)
                    });
                (kernel_basis, ok)
            }
            AffineSolutionField::Inconsistent { .. } => (Vec::new(), false),
        }
    };

    // 2. 修復系 D_S h = rhs を求解
    let repair_sol = solve_affine_field(d_s, rhs, n_vars, zero)?;
    match repair_sol {
        AffineSolutionField::Inconsistent {
            certificate,
            verified,
        } => {
            // psi * D_S = 0 かつ psi * rhs = 1 へ正規化して独立検算
            let mut dot_rhs = zero.zero_like();
            for (c, r) in certificate.iter().zip(rhs) {
                if !c.coeff_is_zero() && !r.coeff_is_zero() {
                    dot_rhs = dot_rhs.add_ref(&c.mul_ref(r));
                }
            }
            let psi: Vec<C> = match dot_rhs.coeff_inv() {
                Some(inv) => certificate.iter().map(|c| c.mul_ref(&inv)).collect(),
                None => certificate,
            };
            let psi_ds_zero = (0..n_vars).all(|col| {
                let mut acc = zero.zero_like();
                for (row_idx, p_i) in psi.iter().enumerate() {
                    if !p_i.coeff_is_zero() && !d_s[row_idx][col].coeff_is_zero() {
                        acc = acc.add_ref(&p_i.mul_ref(&d_s[row_idx][col]));
                    }
                }
                acc.coeff_is_zero()
            });
            let mut psi_rhs = zero.zero_like();
            for (p_i, r_i) in psi.iter().zip(rhs) {
                if !p_i.coeff_is_zero() && !r_i.coeff_is_zero() {
                    psi_rhs = psi_rhs.add_ref(&p_i.mul_ref(r_i));
                }
            }
            let all_ok = verified && gauge_ker_ok && psi_ds_zero && psi_rhs == zero.one_like();
            Ok(ReidentificationGroupoidCert {
                solvable: false,
                var_names: var_names.to_vec(),
                gauge_names: gauge_names.to_vec(),
                particular: None,
                kernel_basis: Vec::new(),
                gauge_space_dim: n_gauge,
                gauge_kernel_basis: gauge_ker
                    .iter()
                    .map(|v| v.iter().map(ToString::to_string).collect())
                    .collect(),
                gauge_orbit_basis: Vec::new(),
                essential_quotient_basis: Vec::new(),
                impossibility_witness_psi: Some(psi.iter().map(ToString::to_string).collect()),
                verified: all_ok,
            })
        }
        AffineSolutionField::Consistent {
            particular,
            kernel_basis,
            verified,
        } => {
            // 独立検算: D_S h_0 = rhs かつ D_S z_i = 0
            let part_ok = mat_vec_field(d_s, &particular, zero) == rhs;
            let ker_ok = kernel_basis.iter().all(|z| {
                mat_vec_field(d_s, z, zero)
                    .iter()
                    .all(RingCoeff::coeff_is_zero)
            });

            // 3. 許容ゲージ空間 B_adm = ker(D_S * d^0) を求め、im(d^0) ∩ ker(D_S) の基底を抽出
            let (orbit_basis, orbit_ok) = if n_gauge == 0 || d0.is_empty() {
                (Vec::new(), true)
            } else {
                let comp = mat_mul_field(d_s, d0, zero);
                let zero_comp = vec![zero.zero_like(); comp.len()];
                match solve_affine_field(&comp, &zero_comp, n_gauge, zero)? {
                    AffineSolutionField::Consistent {
                        kernel_basis: adm_b,
                        verified: adm_v,
                        ..
                    } => {
                        let raw_orbits: Vec<Vec<C>> =
                            adm_b.iter().map(|b| mat_vec_field(d0, b, zero)).collect();
                        let indep_orbits = extract_independent_basis(&raw_orbits, n_vars);
                        let check_in_ker = indep_orbits.iter().all(|u| {
                            mat_vec_field(d_s, u, zero)
                                .iter()
                                .all(RingCoeff::coeff_is_zero)
                        });
                        (indep_orbits, adm_v && check_in_ker)
                    }
                    AffineSolutionField::Inconsistent { .. } => (Vec::new(), false),
                }
            };

            // 4. 商空間 ker(D_S) / (im(d^0) ∩ ker(D_S)) の代表基底を抽出
            let mut combined = orbit_basis.clone();
            combined.extend(kernel_basis.iter().cloned());
            let full_basis = extract_independent_basis(&combined, n_vars);
            let essential_quotient: Vec<Vec<C>> = full_basis[orbit_basis.len()..].to_vec();
            let dim_ok = orbit_basis.len() + essential_quotient.len() == kernel_basis.len();

            let all_ok = verified && gauge_ker_ok && part_ok && ker_ok && orbit_ok && dim_ok;
            Ok(ReidentificationGroupoidCert {
                solvable: true,
                var_names: var_names.to_vec(),
                gauge_names: gauge_names.to_vec(),
                particular: Some(particular.iter().map(ToString::to_string).collect()),
                kernel_basis: kernel_basis
                    .iter()
                    .map(|v| v.iter().map(ToString::to_string).collect())
                    .collect(),
                gauge_space_dim: n_gauge,
                gauge_kernel_basis: gauge_ker
                    .iter()
                    .map(|v| v.iter().map(ToString::to_string).collect())
                    .collect(),
                gauge_orbit_basis: orbit_basis
                    .iter()
                    .map(|v| v.iter().map(ToString::to_string).collect())
                    .collect(),
                essential_quotient_basis: essential_quotient
                    .iter()
                    .map(|v| v.iter().map(ToString::to_string).collect())
                    .collect(),
                impossibility_witness_psi: None,
                verified: all_ok,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebra::scalar::{FpElem, Rat};
    use num_bigint::BigUint;

    #[test]
    fn theorem_22_2_and_23_2_local_reconstruction_non_invertible_and_one_way_bijection_counterexample()
     {
        // 反例（第23章本文）: 1元担体上で r=∅ のモデル M と r={0} のモデル N。
        // 唯一の全単射は前向き保存するが逆向き保存しないため、比較同型から除外される。
        let m_rec = reconstruct_model_from_local_tables(
            "M",
            &["id_op".into()],
            &["r".into()],
            &[LocalTableFragment {
                fragment_id: "f_m".into(),
                observed_elems: vec!["a".into()],
                op_entries: [(("id_op".into(), "a".into()), "a".into())]
                    .into_iter()
                    .collect(),
                rel_entries: [(("r".into(), "a".into()), false)].into_iter().collect(),
            }],
        );
        let n_rec = reconstruct_model_from_local_tables(
            "N",
            &["id_op".into()],
            &["r".into()],
            &[LocalTableFragment {
                fragment_id: "f_n".into(),
                observed_elems: vec!["b".into()],
                op_entries: [(("id_op".into(), "b".into()), "b".into())]
                    .into_iter()
                    .collect(),
                rel_entries: [(("r".into(), "b".into()), true)].into_iter().collect(),
            }],
        );
        assert!(m_rec.consistent && m_rec.total_defined);
        assert!(n_rec.consistent && n_rec.total_defined);
        let enum_res = enumerate_finite_morphisms_and_isos(
            m_rec.model.as_ref().unwrap(),
            n_rec.model.as_ref().unwrap(),
            1024,
        )
        .unwrap();
        assert_eq!(enum_res.all_morphisms.len(), 1);
        assert_eq!(enum_res.comparison_isomorphisms.len(), 0);
        assert_eq!(enum_res.rejected_one_way_bijections, 1);
        assert!(enum_res.verified);

        // 非可逆射を含む 2 元モデルへの全射列挙
        let two_rec = reconstruct_model_from_local_tables(
            "Two",
            &["step".into()],
            &[],
            &[
                LocalTableFragment {
                    fragment_id: "frag0".into(),
                    observed_elems: vec!["0".into()],
                    op_entries: [(("step".into(), "0".into()), "0".into())]
                        .into_iter()
                        .collect(),
                    rel_entries: BTreeMap::new(),
                },
                LocalTableFragment {
                    fragment_id: "frag1".into(),
                    observed_elems: vec!["1".into()],
                    op_entries: [(("step".into(), "1".into()), "0".into())]
                        .into_iter()
                        .collect(),
                    rel_entries: BTreeMap::new(),
                },
            ],
        );
        let two_m = two_rec.model.unwrap();
        let endo = enumerate_finite_morphisms_and_isos(&two_m, &two_m, 1024).unwrap();
        // f(0)=0, f(1)∈{0,1} の 2 射（定数射 1→0 は非可逆、恒等射は比較同型）
        assert_eq!(endo.all_morphisms.len(), 2);
        assert_eq!(endo.non_invertible_morphism_count, 1);
        assert_eq!(endo.comparison_isomorphisms.len(), 1);
        assert!(endo.verified);
    }

    #[test]
    fn theorem_23_2_finite_matrix_reidentification_groupoid_q_and_fp5() {
        let q = |n: i64| Rat::from_int(n);
        // 3 変数 h = (h0, h1, h2)、制約 D_S h = [1, 1, 0] h = 2（ker D_S は 2 次元: (-1,1,0), (0,0,1)）
        // ゲージ作用素 d^0: (b0, b1) -> (b0 - b1, b1 - b0, 0)（ker d^0 は 1 次元: (1,1)、im d^0 = span{(-1,1,0)} ⊂ ker D_S）
        // => essential quotient = ker D_S / im d^0 は 1 次元!
        let d_s = vec![vec![q(1), q(1), q(0)]];
        let rhs = vec![q(2)];
        let d0 = vec![vec![q(1), q(-1)], vec![q(-1), q(1)], vec![q(0), q(0)]];
        let cert = compute_reidentification_groupoid_field(
            &["h0".into(), "h1".into(), "h2".into()],
            &d_s,
            &rhs,
            &["b0".into(), "b1".into()],
            &d0,
            &q(0),
        )
        .unwrap();
        assert!(cert.solvable);
        assert!(cert.verified);
        assert_eq!(cert.kernel_basis.len(), 2);
        assert_eq!(cert.gauge_kernel_basis.len(), 1);
        assert_eq!(cert.gauge_orbit_basis.len(), 1);
        assert_eq!(cert.essential_quotient_basis.len(), 1);

        // 不能ケース over Fp(5): h0 = 1 かつ h0 = 2 -> 線形不能証人 psi が検証される
        let p = BigUint::from(5u32);
        let fp = |n: i64| FpElem::try_new(n.into(), p.clone()).unwrap();
        let d_s_bad = vec![vec![fp(1)], vec![fp(1)]];
        let rhs_bad = vec![fp(1), fp(2)];
        let d0_empty: Vec<Vec<FpElem>> = vec![vec![]];
        let bad_cert = compute_reidentification_groupoid_field(
            &["h0".into()],
            &d_s_bad,
            &rhs_bad,
            &[],
            &d0_empty,
            &fp(0),
        )
        .unwrap();
        assert!(!bad_cert.solvable);
        assert!(bad_cert.verified);
        assert!(bad_cert.impossibility_witness_psi.is_some());
    }
}
