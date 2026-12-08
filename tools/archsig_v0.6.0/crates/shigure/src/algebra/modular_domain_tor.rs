//! AAT 第14章 §14.6（定理 14.13・例 14.14・命題 14.15・命題 14.16）および付録 C §C.8（命題 C.10）:
//! モジュラ量子化 / 係数変更 $R \to S$ における線形部分操作定義域の交差増分
//! $(U_S \cap V_S)/(U \cap V)_S$ と部分操作値写像 $f: U \to N$ の降下可能性判定。

use crate::algebra::artin::rref_field;
use crate::algebra::linear::smith_normal_form_z_with_inverses_and_limits;
use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::{FpElem, RingCoeff};
use crate::algebra::snf::SnfFactorizationZ;
use crate::control::check_cancelled;
use crate::ir::provenance::MathClause;
use crate::ir::term::CoeffDomain;
use crate::limits::{ShigureLimits, with_active_limits};
use archsig_common::canonical::{Json, JsonObject};
use num_bigint::{BigInt, BigUint};
use num_traits::{Signed, Zero};

/// 線形定義域 $(M, U, V, f)$ と変更先係数域 $S$ の入力仕様。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModularDomainSpec {
    pub ambient_dim: usize,
    /// $M = \mathbb{Z}^d / \mathrm{im}(R_M)$ を与える関係列（各要素が長さ `ambient_dim` の列ベクトル）。
    pub ambient_relations: Vec<Vec<BigInt>>,
    /// $U \subseteq M$ の生成列（各要素が長さ `ambient_dim` の列ベクトル）。
    pub u_gens: Vec<Vec<BigInt>>,
    /// $V \subseteq M$ の生成列（各要素が長さ `ambient_dim` の列ベクトル）。
    pub v_gens: Vec<Vec<BigInt>>,
    /// $U$ 上の線形値写像 $f: U \to \mathbb{Z}^k$ の各基底生成元に対する像（長さ `u_gens.len()`、各要素長さ `k`）。
    pub value_map_u: Option<Vec<Vec<BigInt>>>,
    pub target_domain: CoeffDomain,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValueDescentFailure {
    pub u_generator_coeffs: Vec<BigInt>,
    pub f_image_mod_p: Vec<BigInt>,
    pub detail: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModularDomainReport {
    pub target_domain: CoeffDomain,
    pub flat_change: bool,
    pub intersection_growth_dim: usize,
    pub tor1_coker_dim: usize,
    pub leaked_witness_vectors: Vec<Vec<BigInt>>,
    pub value_map_checked: bool,
    pub value_map_descends: bool,
    pub value_descent_failure: Option<ValueDescentFailure>,
    pub verified: bool,
    pub math_clauses: Vec<MathClause>,
}

impl ModularDomainReport {
    pub fn is_obstructed(&self) -> bool {
        self.intersection_growth_dim > 0 || (self.value_map_checked && !self.value_map_descends)
    }

    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::new();
        obj.insert("target_domain".into(), self.target_domain.wire());
        obj.insert("flat_change".into(), Json::Bool(self.flat_change));
        obj.insert(
            "intersection_growth_dim".into(),
            Json::Nat(self.intersection_growth_dim as u64),
        );
        obj.insert(
            "tor1_coker_dim".into(),
            Json::Nat(self.tor1_coker_dim as u64),
        );
        obj.insert(
            "leaked_witness_vectors".into(),
            Json::Arr(
                self.leaked_witness_vectors
                    .iter()
                    .map(|v| Json::Arr(v.iter().map(|x| Json::str(x.to_string())).collect()))
                    .collect(),
            ),
        );
        obj.insert(
            "value_map_checked".into(),
            Json::Bool(self.value_map_checked),
        );
        obj.insert(
            "value_map_descends".into(),
            Json::Bool(self.value_map_descends),
        );
        if let Some(vf) = &self.value_descent_failure {
            obj.insert(
                "value_descent_failure".into(),
                Json::obj([
                    (
                        "u_generator_coeffs",
                        Json::Arr(
                            vf.u_generator_coeffs
                                .iter()
                                .map(|x| Json::str(x.to_string()))
                                .collect(),
                        ),
                    ),
                    (
                        "f_image_mod_p",
                        Json::Arr(
                            vf.f_image_mod_p
                                .iter()
                                .map(|x| Json::str(x.to_string()))
                                .collect(),
                        ),
                    ),
                    ("detail", Json::str(&vf.detail)),
                ]),
            );
        }
        obj.insert("verified".into(), Json::Bool(self.verified));
        obj.insert(
            "math_clauses".into(),
            Json::Arr(
                self.math_clauses
                    .iter()
                    .map(|c| Json::str(c.stable_id()))
                    .collect(),
            ),
        );
        Json::Obj(obj)
    }
}

/// 定理 14.13・命題 14.15・命題 14.16・命題 C.10 に基づき線形定義域の係数変更整合性を検証する。
pub fn analyze_modular_domain_transport(
    spec: &ModularDomainSpec,
    limits: &ShigureLimits,
) -> Result<ModularDomainReport, AlgebraError> {
    validate_spec(spec)?;
    check_cancelled("modular_domain_transport_start")?;

    match &spec.target_domain {
        CoeffDomain::Z | CoeffDomain::Q => {
            if let Some(f_cols) = &spec.value_map_u {
                verify_value_map_well_defined_z(spec, f_cols, limits)?;
            }
            Ok(ModularDomainReport {
                target_domain: spec.target_domain.clone(),
                flat_change: true,
                intersection_growth_dim: 0,
                tor1_coker_dim: 0,
                leaked_witness_vectors: Vec::new(),
                value_map_checked: spec.value_map_u.is_some(),
                value_map_descends: true,
                value_descent_failure: None,
                verified: true,
                math_clauses: vec![MathClause::AatCh14Prop14Dot16],
            })
        }
        CoeffDomain::Fp(p) => {
            if FpElem::new(BigInt::zero(), p.clone()).is_none() {
                return Err(AlgebraError::InvalidPrimeModulus { modulus: p.clone() });
            }
            with_active_limits(limits, || analyze_fp_transport(spec, p, limits))
        }
    }
}

fn analyze_fp_transport(
    spec: &ModularDomainSpec,
    p: &BigUint,
    limits: &ShigureLimits,
) -> Result<ModularDomainReport, AlgebraError> {
    let d = spec.ambient_dim;
    let zero_fp = FpElem::zero(p.clone()).ok_or(AlgebraError::InvalidPrimeModulus {
        modulus: p.clone(),
    })?;

    // 1. Z 上の交差 U \cap V \subseteq M = Z^d / im(R_M)
    let uv_int_gens = compute_z_intersection(d, &spec.ambient_relations, &spec.u_gens, &spec.v_gens, limits)?;

    // 2. M_S = F_p^d / im(R_M mod p) での直接空間計算
    let rel_fp = cols_to_row_matrix_fp(&spec.ambient_relations, d, p)?;
    let rel_rref = rref_or_empty(&rel_fp, d, &zero_fp)?;

    let u_red = reduce_cols_mod_rel(&spec.u_gens, d, p, &rel_rref, &zero_fp)?;
    let v_red = reduce_cols_mod_rel(&spec.v_gens, d, p, &rel_rref, &zero_fp)?;
    let uv_int_red = reduce_cols_mod_rel(&uv_int_gens, d, p, &rel_rref, &zero_fp)?;

    let inter_fp_basis = intersect_spans_fp(&u_red, &v_red, d, &zero_fp)?;
    let uv_int_basis = independent_row_basis(&uv_int_red, d, &zero_fp)?;
    let inter_fp_clean = independent_row_basis(&inter_fp_basis, d, &zero_fp)?;

    let uv_rref = rref_or_empty(&uv_int_basis, d, &zero_fp)?;
    let mut witnesses_fp = Vec::new();
    for w in &inter_fp_clean {
        if !in_row_space_fp(w, &uv_rref) {
            witnesses_fp.push(w.clone());
        }
    }
    let leaked_witness_vectors: Vec<Vec<BigInt>> = witnesses_fp
        .iter()
        .map(|w| w.iter().map(|e| BigInt::from(e.value().clone())).collect())
        .collect();
    let growth_dim = leaked_witness_vectors.len();

    // 3. 命題 C.10 / 定理 14.13 による Tor_1^Z 連結射余核の独立計算
    let tor1_coker_dim = compute_tor1_coker_dim_fp(spec, p, &zero_fp, limits)?;

    // 4. 独立検算：全 witness が U_S に入り V_S に入り (U \cap V)_S に入らない + growth == tor1_coker
    let u_rref = rref_or_empty(&u_red, d, &zero_fp)?;
    let v_rref = rref_or_empty(&v_red, d, &zero_fp)?;
    let witnesses_ok = witnesses_fp
        .iter()
        .all(|w| in_row_space_fp(w, &u_rref) && in_row_space_fp(w, &v_rref) && !in_row_space_fp(w, &uv_rref));
    let mut verified = witnesses_ok && growth_dim == tor1_coker_dim;

    // 5. 命題 14.15 値写像 f: U -> Z^k の降下可否検査
    let mut value_map_checked = false;
    let mut value_map_descends = true;
    let mut value_descent_failure = None;
    let mut clauses = vec![MathClause::AatCh14Thm14Dot13, MathClause::AatAppCPropCDot10];

    if let Some(f_cols) = &spec.value_map_u {
        value_map_checked = true;
        clauses.push(MathClause::AatCh14Prop14Dot15);
        verify_value_map_well_defined_z(spec, f_cols, limits)?;
        let out_dim = f_cols.first().map_or(0, Vec::len);
        if !spec.u_gens.is_empty() && out_dim > 0 {
            // M_S 内での 1 \otimes i(a) == 0 となる係数 a \in F_p^{nu}
            let ker_i = compute_reduced_kernel_fp(&spec.u_gens, d, p, &rel_rref, &zero_fp)?;
            for alpha in ker_i {
                let f_img = apply_cols_fp(f_cols, &alpha, out_dim, p, &zero_fp)?;
                if f_img.iter().any(|x| !x.coeff_is_zero()) {
                    value_map_descends = false;
                    value_descent_failure = Some(ValueDescentFailure {
                        u_generator_coeffs: alpha
                            .iter()
                            .map(|e| BigInt::from(e.value().clone()))
                            .collect(),
                        f_image_mod_p: f_img
                            .iter()
                            .map(|e| BigInt::from(e.value().clone()))
                            .collect(),
                        detail: format!(
                            "value map does not vanish on im(d_U) mod {p}: kernel relation maps to non-zero output"
                        ),
                    });
                    break;
                }
            }
            if !value_map_descends && value_descent_failure.is_none() {
                verified = false;
            }
        }
    }

    Ok(ModularDomainReport {
        target_domain: spec.target_domain.clone(),
        flat_change: false,
        intersection_growth_dim: growth_dim,
        tor1_coker_dim,
        leaked_witness_vectors,
        value_map_checked,
        value_map_descends,
        value_descent_failure,
        verified,
        math_clauses: clauses,
    })
}

fn validate_spec(spec: &ModularDomainSpec) -> Result<(), AlgebraError> {
    let d = spec.ambient_dim;
    for r in spec
        .ambient_relations
        .iter()
        .chain(&spec.u_gens)
        .chain(&spec.v_gens)
    {
        if r.len() != d {
            return Err(AlgebraError::ArityMismatch {
                expected: d,
                actual: r.len(),
            });
        }
    }
    if let Some(f_cols) = &spec.value_map_u {
        if f_cols.len() != spec.u_gens.len() {
            return Err(AlgebraError::ArityMismatch {
                expected: spec.u_gens.len(),
                actual: f_cols.len(),
            });
        }
        if let Some(k) = f_cols.first().map(Vec::len) {
            for col in f_cols {
                if col.len() != k {
                    return Err(AlgebraError::ArityMismatch {
                        expected: k,
                        actual: col.len(),
                    });
                }
            }
        }
    }
    Ok(())
}

fn verify_value_map_well_defined_z(
    spec: &ModularDomainSpec,
    f_cols: &[Vec<BigInt>],
    limits: &ShigureLimits,
) -> Result<(), AlgebraError> {
    if spec.u_gens.is_empty() || f_cols.is_empty() {
        return Ok(());
    }
    let d = spec.ambient_dim;
    let nu = spec.u_gens.len();
    let mr = spec.ambient_relations.len();
    let mut cols: Vec<Vec<BigInt>> = Vec::with_capacity(nu + mr);
    cols.extend(spec.u_gens.iter().cloned());
    cols.extend(spec.ambient_relations.iter().cloned());
    let mat = cols_to_dense_z(d, &cols);
    let snf = SnfFactorizationZ::compute_with_limits(&mat, cols.len(), limits)?;
    let out_dim = f_cols.first().map_or(0, Vec::len);
    for kvec in &snf.kernel_basis {
        let mut sums = vec![BigInt::zero(); out_dim];
        for (f_col, kval) in f_cols.iter().zip(kvec.iter()) {
            for (s, fr) in sums.iter_mut().zip(f_col.iter()) {
                *s += fr * kval;
            }
        }
        if sums.iter().any(|s| !s.is_zero()) {
            return Err(AlgebraError::OutOfScope {
                detail: "value_map_u is not well-defined across Z-relations of U".to_owned(),
            });
        }
    }
    Ok(())
}

fn compute_z_intersection(
    d: usize,
    rel_m: &[Vec<BigInt>],
    u_gens: &[Vec<BigInt>],
    v_gens: &[Vec<BigInt>],
    limits: &ShigureLimits,
) -> Result<Vec<Vec<BigInt>>, AlgebraError> {
    if u_gens.is_empty() || v_gens.is_empty() {
        return Ok(Vec::new());
    }
    let nu = u_gens.len();
    let nv = v_gens.len();
    let mr = rel_m.len();
    let mut cols: Vec<Vec<BigInt>> = Vec::with_capacity(nu + nv + mr);
    cols.extend(u_gens.iter().cloned());
    for v in v_gens {
        cols.push(v.iter().map(|x| -x).collect());
    }
    cols.extend(rel_m.iter().cloned());
    let mat = cols_to_dense_z(d, &cols);
    let snf = SnfFactorizationZ::compute_with_limits(&mat, cols.len(), limits)?;
    let mut out = Vec::with_capacity(snf.kernel_basis.len());
    for kv in &snf.kernel_basis {
        let mut vec_u = vec![BigInt::zero(); d];
        for j in 0..nu {
            for r in 0..d {
                vec_u[r] += &u_gens[j][r] * &kv[j];
            }
        }
        out.push(vec_u);
    }
    Ok(out)
}

fn compute_tor1_coker_dim_fp(
    spec: &ModularDomainSpec,
    p: &BigUint,
    zero_fp: &FpElem,
    limits: &ShigureLimits,
) -> Result<usize, AlgebraError> {
    let d = spec.ambient_dim;
    let p_int = BigInt::from(p.clone());

    // Helper: compute SNF decomposition of Z^d / im(K) and extract p-torsion generators
    // represented in Z^d coordinates along with U matrix and torsion divisors d_i where p | d_i.
    struct QuotientPData {
        u_mat: Vec<Vec<BigInt>>,
        p_torsion_rows: Vec<(usize, BigInt)>, // (row_idx, d_i / p)
        lifts_z: Vec<Vec<BigInt>>,
    }
    let build_q = |cols: Vec<Vec<BigInt>>| -> Result<QuotientPData, AlgebraError> {
        if cols.is_empty() {
            return Ok(QuotientPData {
                u_mat: Vec::new(),
                p_torsion_rows: Vec::new(),
                lifts_z: Vec::new(),
            });
        }
        let num_cols = cols.len();
        let mat = cols_to_dense_z(d, &cols);
        let with_inv = smith_normal_form_z_with_inverses_and_limits(&mat, num_cols, limits)?;
        let u_inv = with_inv.u_inv.ok_or_else(|| AlgebraError::OutOfScope {
            detail: "SNF inverse missing for Tor1 calculation".to_owned(),
        })?;
        let mut p_rows = Vec::new();
        let mut lifts = Vec::new();
        for (i, d_val) in with_inv.snf.diagonals.iter().enumerate() {
            let abs_d = d_val.abs();
            if abs_d > BigInt::zero() && (&abs_d % &p_int).is_zero() {
                let scale = &abs_d / &p_int;
                let lift: Vec<BigInt> = (0..d).map(|r| &u_inv[r][i] * &scale).collect();
                p_rows.push((i, scale));
                lifts.push(lift);
            }
        }
        Ok(QuotientPData {
            u_mat: with_inv.snf.u,
            p_torsion_rows: p_rows,
            lifts_z: lifts,
        })
    };

    let mut cols_u = spec.u_gens.clone();
    cols_u.extend(spec.ambient_relations.iter().cloned());
    let mut cols_v = spec.v_gens.clone();
    cols_v.extend(spec.ambient_relations.iter().cloned());
    let mut cols_q = spec.u_gens.clone();
    cols_q.extend(spec.v_gens.iter().cloned());
    cols_q.extend(spec.ambient_relations.iter().cloned());

    let mu_p = build_q(cols_u)?;
    let mv_p = build_q(cols_v)?;
    let q_p = build_q(cols_q)?;

    let q_dim = q_p.p_torsion_rows.len();
    if q_dim == 0 {
        return Ok(0);
    }

    let to_q_p_coords = |x_z: &[BigInt], sign: i64| -> Result<Vec<FpElem>, AlgebraError> {
        let mut coords = Vec::with_capacity(q_dim);
        for &(row_i, ref scale) in &q_p.p_torsion_rows {
            let mut dot = BigInt::zero();
            for (u_ic, xz_c) in q_p.u_mat[row_i].iter().take(d).zip(x_z.iter()) {
                dot += u_ic * xz_c;
            }
            dot *= sign;
            let q_val = &dot / scale;
            let fe = FpElem::new(q_val, p.clone()).ok_or(AlgebraError::InvalidPrimeModulus {
                modulus: p.clone(),
            })?;
            coords.push(fe);
        }
        Ok(coords)
    };

    let mut im_rows = Vec::with_capacity(mu_p.lifts_z.len() + mv_p.lifts_z.len());
    for l in &mu_p.lifts_z {
        im_rows.push(to_q_p_coords(l, 1)?);
    }
    for l in &mv_p.lifts_z {
        im_rows.push(to_q_p_coords(l, -1)?);
    }
    let im_rk = if im_rows.is_empty() {
        0
    } else {
        rref_field(&im_rows, q_dim, zero_fp)?.rank
    };
    Ok(q_dim.saturating_sub(im_rk))
}

fn cols_to_dense_z(rows: usize, cols: &[Vec<BigInt>]) -> Vec<Vec<BigInt>> {
    let mut mat = vec![vec![BigInt::zero(); cols.len()]; rows];
    for (c, col) in cols.iter().enumerate() {
        for r in 0..rows {
            mat[r][c] = col[r].clone();
        }
    }
    mat
}

fn cols_to_row_matrix_fp(
    cols: &[Vec<BigInt>],
    d: usize,
    p: &BigUint,
) -> Result<Vec<Vec<FpElem>>, AlgebraError> {
    let mut rows = Vec::with_capacity(cols.len());
    for c in cols {
        let mut r = Vec::with_capacity(d);
        for x in c {
            r.push(
                FpElem::new(x.clone(), p.clone()).ok_or(AlgebraError::InvalidPrimeModulus {
                    modulus: p.clone(),
                })?,
            );
        }
        rows.push(r);
    }
    Ok(rows)
}

fn rref_or_empty(
    rows: &[Vec<FpElem>],
    ncols: usize,
    zero_fp: &FpElem,
) -> Result<Vec<(usize, Vec<FpElem>)>, AlgebraError> {
    if rows.is_empty() {
        return Ok(Vec::new());
    }
    let rr = rref_field(rows, ncols, zero_fp)?;
    Ok(rr
        .pivot_cols
        .into_iter()
        .enumerate()
        .map(|(i, pc)| (pc, rr.matrix[i].clone()))
        .collect())
}

fn reduce_vec_mod_rref(mut v: Vec<FpElem>, rref: &[(usize, Vec<FpElem>)]) -> Vec<FpElem> {
    for (pc, prow) in rref {
        if !v[*pc].coeff_is_zero() {
            let factor = v[*pc].clone();
            for (dst, pv) in v.iter_mut().zip(prow) {
                let sub = factor.mul_ref(pv);
                *dst = dst.sub_ref(&sub);
            }
        }
    }
    v
}

fn in_row_space_fp(v: &[FpElem], rref: &[(usize, Vec<FpElem>)]) -> bool {
    let red = reduce_vec_mod_rref(v.to_vec(), rref);
    red.iter().all(RingCoeff::coeff_is_zero)
}

fn reduce_cols_mod_rel(
    cols: &[Vec<BigInt>],
    d: usize,
    p: &BigUint,
    rel_rref: &[(usize, Vec<FpElem>)],
    _zero_fp: &FpElem,
) -> Result<Vec<Vec<FpElem>>, AlgebraError> {
    let raw = cols_to_row_matrix_fp(cols, d, p)?;
    Ok(raw
        .into_iter()
        .map(|row| reduce_vec_mod_rref(row, rel_rref))
        .collect())
}

fn independent_row_basis(
    rows: &[Vec<FpElem>],
    d: usize,
    zero_fp: &FpElem,
) -> Result<Vec<Vec<FpElem>>, AlgebraError> {
    Ok(rref_or_empty(rows, d, zero_fp)?
        .into_iter()
        .map(|(_, r)| r)
        .collect())
}

fn intersect_spans_fp(
    u_rows: &[Vec<FpElem>],
    v_rows: &[Vec<FpElem>],
    d: usize,
    zero_fp: &FpElem,
) -> Result<Vec<Vec<FpElem>>, AlgebraError> {
    if u_rows.is_empty() || v_rows.is_empty() {
        return Ok(Vec::new());
    }
    let nu = u_rows.len();
    let nv = v_rows.len();
    let total_c = nu + nv;
    let mut eq_mat = vec![vec![zero_fp.zero_like(); total_c]; d];
    for r in 0..d {
        for (j, urow) in u_rows.iter().enumerate() {
            eq_mat[r][j] = urow[r].clone();
        }
        for (j, vrow) in v_rows.iter().enumerate() {
            eq_mat[r][nu + j] = zero_fp.sub_ref(&vrow[r]);
        }
    }
    let rr = rref_field(&eq_mat, total_c, zero_fp)?;
    let mut basis = Vec::new();
    for free_col in 0..total_c {
        if rr.pivot_cols.contains(&free_col) {
            continue;
        }
        let mut alphas = vec![zero_fp.zero_like(); nu];
        if free_col < nu {
            alphas[free_col] = zero_fp.one_like();
        }
        for (ri, &pc) in rr.pivot_cols.iter().enumerate() {
            if pc < nu {
                alphas[pc] = zero_fp.sub_ref(&rr.matrix[ri][free_col]);
            }
        }
        let mut w = vec![zero_fp.zero_like(); d];
        for (j, urow) in u_rows.iter().enumerate() {
            for r in 0..d {
                w[r] = w[r].add_ref(&alphas[j].mul_ref(&urow[r]));
            }
        }
        if w.iter().any(|x| !x.coeff_is_zero()) {
            basis.push(w);
        }
    }
    Ok(basis)
}

fn compute_reduced_kernel_fp(
    u_gens: &[Vec<BigInt>],
    d: usize,
    p: &BigUint,
    rel_rref: &[(usize, Vec<FpElem>)],
    zero_fp: &FpElem,
) -> Result<Vec<Vec<FpElem>>, AlgebraError> {
    let u_red = reduce_cols_mod_rel(u_gens, d, p, rel_rref, zero_fp)?;
    let nu = u_red.len();
    let mut mat = vec![vec![zero_fp.zero_like(); nu]; d];
    for (j, ur) in u_red.iter().enumerate() {
        for r in 0..d {
            mat[r][j] = ur[r].clone();
        }
    }
    let rr = rref_field(&mat, nu, zero_fp)?;
    let mut ker = Vec::new();
    for free_col in 0..nu {
        if rr.pivot_cols.contains(&free_col) {
            continue;
        }
        let mut a = vec![zero_fp.zero_like(); nu];
        a[free_col] = zero_fp.one_like();
        for (ri, &pc) in rr.pivot_cols.iter().enumerate() {
            a[pc] = zero_fp.sub_ref(&rr.matrix[ri][free_col]);
        }
        ker.push(a);
    }
    Ok(ker)
}

fn apply_cols_fp(
    f_cols: &[Vec<BigInt>],
    alpha: &[FpElem],
    out_dim: usize,
    p: &BigUint,
    zero_fp: &FpElem,
) -> Result<Vec<FpElem>, AlgebraError> {
    let mut out = vec![zero_fp.zero_like(); out_dim];
    for (j, fcol) in f_cols.iter().enumerate() {
        for r in 0..out_dim {
            let fe = FpElem::new(fcol[r].clone(), p.clone()).ok_or(
                AlgebraError::InvalidPrimeModulus {
                    modulus: p.clone(),
                },
            )?;
            out[r] = out[r].add_ref(&alpha[j].mul_ref(&fe));
        }
    }
    Ok(out)
}
