//! AAT 第16章 §16.13（構成 16.31・定理 16.32）および付録 D §D.5–D.6（補題 D.6・構成 D.7・定理 D.8・命題 D.9・例 D.10）:
//! 原始線形自己準同型からの特性多項式スペクトル根診断（フレーム不変比較）および
//! パラメータ付きモニック特性多項式 $P(z, t) \in \mathbb{Q}[t][z]$ の無平方化・判別式・モノドロミー固定点（大域根切断）判定。

use super::spectral_monodromy_poly::{
    format_poly_1d, format_poly_2d, t_add, t_div_rem, t_eval, t_mul, t_neg, t_scale,
    t_sqfree_monic, t_sqrt_exact, t_sub, t_trim, z_deriv, z_eval_section, z_gcd_monic,
    z_monic_div_exact,
};
use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::control::check_cancelled;
use crate::ir::provenance::MathClause;
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use archsig_common::canonical::{Json, JsonObject};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// $\mathbb{Q}[t]$ 上の 1 変数多項式（昇べき `[c_0, c_1, ...]`、末尾零なし）。
pub type PolyT = Vec<Rat>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpectralComparisonReport {
    pub coarse_char_poly: String,
    pub fine_char_poly: String,
    pub coarse_sqfree_poly: String,
    pub fine_sqfree_poly: String,
    pub spectra_matched: bool,
    pub sqfree_matched: bool,
    pub verified: bool,
    pub math_clauses: Vec<MathClause>,
}

impl SpectralComparisonReport {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("coarse_char_poly", Json::str(&self.coarse_char_poly)),
            ("fine_char_poly", Json::str(&self.fine_char_poly)),
            ("coarse_sqfree_poly", Json::str(&self.coarse_sqfree_poly)),
            ("fine_sqfree_poly", Json::str(&self.fine_sqfree_poly)),
            ("spectra_matched", Json::Bool(self.spectra_matched)),
            ("sqfree_matched", Json::Bool(self.sqfree_matched)),
            ("verified", Json::Bool(self.verified)),
            (
                "math_clauses",
                Json::Arr(
                    self.math_clauses
                        .iter()
                        .map(|c| Json::str(c.stable_id()))
                        .collect(),
                ),
            ),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MonodromySelectionReport {
    pub param_name: String,
    pub char_poly: String,
    pub separable_poly: String,
    pub discriminant_poly: String,
    pub separable_degree_z: usize,
    pub global_sections: Vec<String>,
    pub global_mode_selectable: bool,
    pub all_roots_split: bool,
    pub two_invertible_in_diag_ring: bool,
    pub verified: bool,
    pub math_clauses: Vec<MathClause>,
}

impl MonodromySelectionReport {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::new();
        obj.insert("param_name".into(), Json::str(&self.param_name));
        obj.insert("char_poly".into(), Json::str(&self.char_poly));
        obj.insert("separable_poly".into(), Json::str(&self.separable_poly));
        obj.insert(
            "discriminant_poly".into(),
            Json::str(&self.discriminant_poly),
        );
        obj.insert(
            "separable_degree_z".into(),
            Json::Nat(self.separable_degree_z as u64),
        );
        obj.insert(
            "global_sections".into(),
            Json::Arr(self.global_sections.iter().map(Json::str).collect()),
        );
        obj.insert(
            "global_mode_selectable".into(),
            Json::Bool(self.global_mode_selectable),
        );
        obj.insert("all_roots_split".into(), Json::Bool(self.all_roots_split));
        obj.insert(
            "two_invertible_in_diag_ring".into(),
            Json::Bool(self.two_invertible_in_diag_ring),
        );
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

/// 任意可換環上の Berkowitz アルゴリズムによる $\det(z I - A)$ 計算（除算不要、最高次先頭 `[1, c_{n-1}, ..., c_0]` を返却後、昇べき `[c_0, ..., c_{n-1}, 1]` へ変換）。
pub fn char_poly_ring<T: Clone>(
    mat: &[Vec<T>],
    zero: &T,
    one: &T,
    add: &impl Fn(&T, &T) -> Result<T, AlgebraError>,
    sub: &impl Fn(&T, &T) -> Result<T, AlgebraError>,
    mul: &impl Fn(&T, &T) -> Result<T, AlgebraError>,
    neg: &impl Fn(&T) -> T,
) -> Result<Vec<T>, AlgebraError> {
    let n = mat.len();
    for row in mat {
        if row.len() != n {
            return Err(AlgebraError::ArityMismatch {
                expected: n,
                actual: row.len(),
            });
        }
    }
    if n == 0 {
        return Ok(vec![one.clone()]);
    }
    if n == 1 {
        return Ok(vec![neg(&mat[0][0]), one.clone()]);
    }

    // 帰納的 Berkowitz: 先頭要素を剥離した右下小行列 M' から漸化式 p_M = T * p_{M'}
    let mut cur_p_desc = vec![one.clone()]; // p_{empty} = 1
    for start in (0..n).rev() {
        check_cancelled("berkowitz_char_poly")?;
        let m_len = n - start; // cur size
        let a00 = &mat[start][start];
        let r_len = m_len - 1;
        let mut t_first_col = Vec::with_capacity(m_len + 1);
        t_first_col.push(one.clone());
        t_first_col.push(neg(a00));
        if r_len > 0 {
            let r_row: Vec<T> = mat[start][start + 1..n].to_vec();
            let mut pow_s: Vec<T> = (start + 1..n).map(|i| mat[i][start].clone()).collect();
            for k in 0..r_len {
                let mut dot = zero.clone();
                for j in 0..r_len {
                    let prod = mul(&r_row[j], &pow_s[j])?;
                    dot = add(&dot, &prod)?;
                }
                t_first_col.push(neg(&dot));
                if k + 1 < r_len {
                    let mut next_s = vec![zero.clone(); r_len];
                    for i in 0..r_len {
                        let mut sum = zero.clone();
                        for j in 0..r_len {
                            let prod = mul(&mat[start + 1 + i][start + 1 + j], &pow_s[j])?;
                            sum = add(&sum, &prod)?;
                        }
                        next_s[i] = sum;
                    }
                    pow_s = next_s;
                }
            }
        }
        // Toeplitz mat-vec: next_p_desc[i] = sum_{j=0..=i} t_first_col[i-j] * cur_p_desc[j]
        let mut next_p = vec![zero.clone(); m_len + 1];
        for (i, slot) in next_p.iter_mut().enumerate() {
            let mut sum = zero.clone();
            for (j, cp) in cur_p_desc.iter().enumerate() {
                if j <= i {
                    let prod = mul(&t_first_col[i - j], cp)?;
                    sum = add(&sum, &prod)?;
                }
            }
            *slot = sum;
        }
        cur_p_desc = next_p;
    }

    let _ = sub;
    cur_p_desc.reverse(); // ascending degree [c_0, ..., c_{n-1}, 1]
    Ok(cur_p_desc)
}

/// 体係数の正方行列配列に対し $\prod_s \det(z I - A_s)$ を構成 16.31 に従い構築する。
pub fn prod_char_poly_q(
    mats: &[Vec<Vec<Rat>>],
    limits: &ShigureLimits,
) -> Result<Vec<Rat>, AlgebraError> {
    let mut acc = vec![Rat::one()];
    for mat in mats {
        let cp = char_poly_ring(
            mat,
            &Rat::zero(),
            &Rat::one(),
            &|a, b| {
                let r = a.add_ref(b);
                limits.check_rat_bits(&r, "char_poly add")?;
                Ok(r)
            },
            &|a, b| {
                let r = a.sub_ref(b);
                limits.check_rat_bits(&r, "char_poly sub")?;
                Ok(r)
            },
            &|a, b| {
                let r = a.mul_ref(b);
                limits.check_rat_bits(&r, "char_poly mul")?;
                Ok(r)
            },
            &|a| a.neg_ref(),
        )?;
        acc = t_mul(&acc, &cp, limits)?;
    }
    Ok(acc)
}

/// 粗・細パッチ上の線形自己準同型群の特性多項式・無平方スペクトル一致を検証（構成 16.31・定理 16.32）。
pub fn compare_spectral_patches(
    coarse_mats: &[Vec<Vec<Rat>>],
    fine_mats: &[Vec<Vec<Rat>>],
    limits: &ShigureLimits,
) -> Result<SpectralComparisonReport, AlgebraError> {
    let cp_c = prod_char_poly_q(coarse_mats, limits)?;
    let cp_f = prod_char_poly_q(fine_mats, limits)?;
    let sq_c = t_sqfree_monic(&cp_c, limits)?;
    let sq_f = t_sqfree_monic(&cp_f, limits)?;
    let spectra_matched = cp_c == cp_f;
    let sqfree_matched = sq_c == sq_f;

    let (_, rem_c) = t_div_rem(&cp_c, &sq_c, limits)?;
    let (_, rem_f) = t_div_rem(&cp_f, &sq_f, limits)?;
    let verified = rem_c.is_empty() && rem_f.is_empty();

    Ok(SpectralComparisonReport {
        coarse_char_poly: format_poly_1d(&cp_c, "z"),
        fine_char_poly: format_poly_1d(&cp_f, "z"),
        coarse_sqfree_poly: format_poly_1d(&sq_c, "z"),
        fine_sqfree_poly: format_poly_1d(&sq_f, "z"),
        spectra_matched,
        sqfree_matched,
        verified,
        math_clauses: vec![
            MathClause::AatCh16Const16Dot31,
            MathClause::AatCh16Thm16Dot32,
        ],
    })
}

/// パラメータ $t$ を含む線形作用素行列 $A(t)$ に対し、特性多項式 $P(z, t)$・無平方部分 $P_{\mathrm{sep}}$・
/// 判別式 $\Delta(t)$・大域根切断 $a(t) \in \mathbb{Q}[t]$ の有無（命題 D.9・例 D.10）を判定・検算する。
pub fn analyze_parametric_monodromy_q(
    param_name: &str,
    mat_t: &[Vec<Vec<Rat>>],
    diag_char_two: bool,
    limits: &ShigureLimits,
) -> Result<MonodromySelectionReport, AlgebraError> {
    let p_full = char_poly_param_q(mat_t, limits)?;
    let p_deriv = z_deriv(&p_full, limits)?;
    let g = if p_deriv.is_empty() {
        p_full.clone()
    } else {
        z_gcd_monic(&p_full, &p_deriv, limits)?
    };
    let p_sep = if g.len() <= 1 {
        p_full.clone()
    } else {
        z_monic_div_exact(&p_full, &g, limits)?
    };

    let sep_deg = p_sep.len().saturating_sub(1);
    let dp_sep = z_deriv(&p_sep, limits)?;
    let disc = if sep_deg <= 1 {
        vec![Rat::one()]
    } else {
        let res = sylvester_det_t(&p_sep, &dp_sep, limits)?;
        // Discriminant convention: (-1)^{d(d-1)/2} * Res_z(P, P') (monic P)
        if ((sep_deg * sep_deg.saturating_sub(1)) / 2) % 2 == 1 {
            t_neg(&res)
        } else {
            res
        }
    };

    let sections = find_global_sections(&p_sep, &disc, limits)?;
    let verified = sections
        .iter()
        .all(|a| z_eval_section(&p_sep, a, limits).is_ok_and(|r| r.is_empty()));

    let section_strs: Vec<String> = sections
        .iter()
        .map(|s| format_poly_1d(s, param_name))
        .collect();

    Ok(MonodromySelectionReport {
        param_name: param_name.to_owned(),
        char_poly: format_poly_2d(&p_full, "z", param_name),
        separable_poly: format_poly_2d(&p_sep, "z", param_name),
        discriminant_poly: format_poly_1d(&disc, param_name),
        separable_degree_z: sep_deg,
        global_sections: section_strs.clone(),
        global_mode_selectable: !sections.is_empty(),
        all_roots_split: sep_deg > 0 && sections.len() == sep_deg,
        two_invertible_in_diag_ring: !diag_char_two,
        verified,
        math_clauses: vec![
            MathClause::AatCh16Const16Dot31,
            MathClause::AatCh16Thm16Dot32,
            MathClause::AatAppDLemDDot6,
            MathClause::AatAppDThmDDot8,
            MathClause::AatAppDPropDDot9,
        ],
    })
}

fn char_poly_param_q(
    mat_t: &[Vec<PolyT>],
    limits: &ShigureLimits,
) -> Result<Vec<PolyT>, AlgebraError> {
    let mut trimmed = mat_t.to_vec();
    for row in &mut trimmed {
        for cell in row {
            t_trim(cell);
        }
    }
    char_poly_ring(
        &trimmed,
        &Vec::new(),
        &vec![Rat::one()],
        &|a, b| t_add(a, b, limits),
        &|a, b| t_sub(a, b, limits),
        &|a, b| t_mul(a, b, limits),
        &|a| t_neg(a),
    )
}

fn find_global_sections(
    p_sep: &[PolyT],
    disc: &[Rat],
    limits: &ShigureLimits,
) -> Result<Vec<PolyT>, AlgebraError> {
    let d = p_sep.len().saturating_sub(1);
    if d == 0 {
        return Ok(Vec::new());
    }
    if d == 1 {
        return Ok(vec![t_neg(&p_sep[0])]);
    }
    if d == 2 {
        // p_sep = c_0 + b z + z^2 => delta = b^2 - 4 c_0
        let b_sq = t_mul(&p_sep[1], &p_sep[1], limits)?;
        let four_c = t_scale(&p_sep[0], &Rat::from_int(4), limits)?;
        let delta = t_sub(&b_sq, &four_c, limits)?;
        let Some(sqrt_d) = t_sqrt_exact(&delta, limits)? else {
            return Ok(Vec::new());
        };
        let half =
            Rat::new(BigInt::from(1), BigInt::from(2)).ok_or_else(|| AlgebraError::OutOfScope {
                detail: "internal division by 2 failed".to_owned(),
            })?;
        let neg_b = t_neg(&p_sep[1]);
        let r1 = t_scale(&t_add(&neg_b, &sqrt_d, limits)?, &half, limits)?;
        let r2 = t_scale(&t_sub(&neg_b, &sqrt_d, limits)?, &half, limits)?;
        let mut out = vec![r1.clone()];
        if r2 != r1 {
            out.push(r2);
        }
        return Ok(out);
    }

    // d >= 3: Lagrange root reconstruction across non-degenerate integer t_k points
    let mut max_deg = 0usize;
    for k in 1..=d {
        let coeff = &p_sep[d - k];
        if !coeff.is_empty() {
            max_deg = max_deg.max((coeff.len() - 1) / k);
        }
    }
    let need = max_deg + 1;
    let mut pts = Vec::with_capacity(need);
    let mut root_sets = Vec::with_capacity(need);
    let mut cand_t = 0i64;
    while pts.len() < need {
        check_cancelled("monodromy_interp_points")?;
        if cand_t > 1000 {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: 1000,
                observed: cand_t as u64,
                detail: "discriminant vanished on all tested integer parameters".to_owned(),
            });
        }
        let tk = Rat::from_int(cand_t);
        if !t_eval(disc, &tk).is_zero() {
            let poly_z: Vec<Rat> = p_sep.iter().map(|c| t_eval(c, &tk)).collect();
            let roots = rational_roots_monic_q(&poly_z, limits)?;
            if roots.is_empty() {
                return Ok(Vec::new());
            }
            pts.push(tk);
            root_sets.push(roots);
        }
        cand_t += 1;
    }

    let mut total_combos = 1usize;
    for rs in &root_sets {
        total_combos = total_combos.saturating_mul(rs.len());
        if total_combos > limits.max_enum_points {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: limits.max_enum_points as u64,
                observed: total_combos as u64,
                detail: "monodromy section interpolation combinations exceeded max_enum_points"
                    .to_owned(),
            });
        }
    }

    let mut out = Vec::new();
    let mut chosen = Vec::with_capacity(need);
    enum_interp_sections(p_sep, &pts, &root_sets, 0, &mut chosen, &mut out, limits)?;
    Ok(out)
}

fn enum_interp_sections(
    p_sep: &[PolyT],
    pts: &[Rat],
    root_sets: &[Vec<Rat>],
    idx: usize,
    chosen: &mut Vec<Rat>,
    out: &mut Vec<PolyT>,
    limits: &ShigureLimits,
) -> Result<(), AlgebraError> {
    if idx == pts.len() {
        check_cancelled("monodromy_enum_section")?;
        let candidate = lagrange_interp(pts, chosen, limits)?;
        if z_eval_section(p_sep, &candidate, limits)?.is_empty() && !out.contains(&candidate) {
            out.push(candidate);
        }
        return Ok(());
    }
    for r in &root_sets[idx] {
        chosen.push(r.clone());
        enum_interp_sections(p_sep, pts, root_sets, idx + 1, chosen, out, limits)?;
        chosen.pop();
    }
    Ok(())
}

fn lagrange_interp(
    pts: &[Rat],
    vals: &[Rat],
    limits: &ShigureLimits,
) -> Result<PolyT, AlgebraError> {
    let mut acc = Vec::new();
    for i in 0..pts.len() {
        let mut basis = vec![vals[i].clone()];
        let mut denom = Rat::one();
        for j in 0..pts.len() {
            if i == j {
                continue;
            }
            let diff = pts[i].sub_ref(&pts[j]);
            denom = denom.mul_ref(&diff);
            let factor = vec![pts[j].neg_ref(), Rat::one()];
            basis = t_mul(&basis, &factor, limits)?;
        }
        let inv_d = denom.inv().ok_or_else(|| AlgebraError::OutOfScope {
            detail: "lagrange interpolation encountered duplicate evaluation point".to_owned(),
        })?;
        let scaled = t_scale(&basis, &inv_d, limits)?;
        acc = t_add(&acc, &scaled, limits)?;
    }
    Ok(acc)
}

pub(crate) fn rational_roots_monic_q(
    poly: &[Rat],
    limits: &ShigureLimits,
) -> Result<Vec<Rat>, AlgebraError> {
    if poly.len() <= 1 {
        return Ok(Vec::new());
    }
    let mut roots = Vec::new();
    if poly[0].is_zero() {
        roots.push(Rat::zero());
    }
    // Scale by LCM of denominators -> integer polynomial a_n z^d + ... + a_0
    let mut lcm_d = BigInt::one();
    for c in poly {
        lcm_d = lcm_d.lcm(c.den());
    }
    let ints: Vec<BigInt> = poly.iter().map(|c| c.num() * (&lcm_d / c.den())).collect();
    let non_zero_const = ints.iter().position(|x| !x.is_zero());
    let Some(start) = non_zero_const else {
        return Ok(vec![Rat::zero()]);
    };
    let a0 = ints[start].abs();
    let ad = ints[ints.len() - 1].abs();
    let p_divs = small_int_divisors(&a0, limits)?;
    let q_divs = small_int_divisors(&ad, limits)?;
    for pd in &p_divs {
        for qd in &q_divs {
            if pd.gcd(qd) != BigInt::one() {
                continue;
            }
            for sign in [1i64, -1i64] {
                if let Some(cand) = Rat::new(pd * sign, qd.clone()) {
                    if roots.contains(&cand) {
                        continue;
                    }
                    if t_eval(poly, &cand).is_zero() {
                        roots.push(cand);
                    }
                }
            }
        }
    }
    Ok(roots)
}

fn small_int_divisors(n: &BigInt, limits: &ShigureLimits) -> Result<Vec<BigInt>, AlgebraError> {
    if n.is_zero() {
        return Ok(Vec::new());
    }
    let abs = n.abs();
    if abs > BigInt::from(limits.max_rational_root_coeff) {
        let observed = abs
            .to_u64()
            .unwrap_or(u64::MAX)
            .max(limits.max_rational_root_coeff.saturating_add(1));
        return Err(AlgebraError::ResourceLimitExceeded {
            limit_name: "max_rational_root_coeff".to_owned(),
            limit: limits.max_rational_root_coeff,
            observed,
            detail: "constant/leading coefficient exceeds max_rational_root_coeff".to_owned(),
        });
    }
    let Some(val) = abs.to_u64() else {
        return Err(AlgebraError::ResourceLimitExceeded {
            limit_name: "max_rational_root_coeff".to_owned(),
            limit: limits.max_rational_root_coeff,
            observed: u64::MAX,
            detail: "constant/leading coefficient exceeds u64 rational root search bound"
                .to_owned(),
        });
    };
    let div_cap = limits.max_rational_root_divisors;
    let mut divs = Vec::new();
    let mut i = 1u64;
    while i <= val / i {
        if val.is_multiple_of(i) {
            divs.push(BigInt::from(i));
            let q = val / i;
            if i != q {
                divs.push(BigInt::from(q));
            }
            if divs.len() > div_cap {
                return Err(AlgebraError::ResourceLimitExceeded {
                    limit_name: "max_rational_root_divisors".to_owned(),
                    limit: div_cap as u64,
                    observed: divs.len() as u64,
                    detail: format!(
                        "divisor count exceeded max_rational_root_divisors ({div_cap})"
                    ),
                });
            }
        }
        i += 1;
    }
    Ok(divs)
}

fn sylvester_det_t(
    f: &[PolyT],
    g: &[PolyT],
    limits: &ShigureLimits,
) -> Result<PolyT, AlgebraError> {
    let df = f.len().saturating_sub(1);
    let dg = g.len().saturating_sub(1);
    let dim = df + dg;
    let mut mat = vec![vec![Vec::new(); dim]; dim];
    for r in 0..dg {
        for (j, cj) in f.iter().rev().enumerate() {
            mat[r][r + j] = cj.clone();
        }
    }
    for r in 0..df {
        for (j, cj) in g.iter().rev().enumerate() {
            mat[dg + r][r + j] = cj.clone();
        }
    }
    let cp = char_poly_param_q(&mat, limits)?;
    if cp.is_empty() {
        return Ok(Vec::new());
    }
    // det(zI - M) constant term is (-1)^dim * det(M)
    Ok(if dim.is_multiple_of(2) {
        cp[0].clone()
    } else {
        t_neg(&cp[0])
    })
}
