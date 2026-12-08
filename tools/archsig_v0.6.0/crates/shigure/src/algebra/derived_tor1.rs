//! AAT 第12章 §12.5（定理 12.9・例 12.10）および付録 C §C.3:
//! 共通の周囲環 $B = k[x_1, \dots, x_n]$ 上の複数 Law イデアル $I_1, I_2$ に対する導来交差
//! $\mathrm{Tor}_1^B(B/I_1, B/I_2) \cong (I_1 \cap I_2)/(I_1 I_2)$ 診断核。

use crate::algebra::MonomialOrder;
use crate::algebra::groebner_field::GroebnerBasisField;
use crate::algebra::poly::{AlgebraError, Monomial, Poly, VarOrder};
use crate::algebra::syzygy::FieldCoeff;
use crate::control::check_cancelled;
use crate::ir::provenance::MathClause;
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use archsig_common::canonical::{Json, JsonObject};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DerivedTor1Report {
    pub vars: Vec<String>,
    pub tor1_nonzero: bool,
    pub common_solution_exists: bool,
    pub intersection_gb_len: usize,
    pub product_gb_len: usize,
    pub tor1_witness_polys: Vec<String>,
    pub verified: bool,
    pub math_clauses: Vec<MathClause>,
}

impl DerivedTor1Report {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::new();
        obj.insert(
            "vars".into(),
            Json::Arr(self.vars.iter().map(Json::str).collect()),
        );
        obj.insert("tor1_nonzero".into(), Json::Bool(self.tor1_nonzero));
        obj.insert(
            "common_solution_exists".into(),
            Json::Bool(self.common_solution_exists),
        );
        obj.insert(
            "intersection_gb_len".into(),
            Json::Nat(self.intersection_gb_len as u64),
        );
        obj.insert(
            "product_gb_len".into(),
            Json::Nat(self.product_gb_len as u64),
        );
        obj.insert(
            "tor1_witness_polys".into(),
            Json::Arr(self.tor1_witness_polys.iter().map(Json::str).collect()),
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

/// 体 $k$ 上の多項式環 $B = k[\text{vars}]$ において $(I_1 \cap I_2)/(I_1 I_2)$ の非零性を判定・検算する。
pub fn analyze_derived_intersection_tor1<F: FieldCoeff>(
    vars: &VarOrder,
    i1_gens: &[Poly<F>],
    i2_gens: &[Poly<F>],
    zero_coeff: F,
    limits: &ShigureLimits,
) -> Result<DerivedTor1Report, AlgebraError> {
    let n = vars.len();
    for p in i1_gens.iter().chain(i2_gens) {
        if p.num_vars() != n {
            return Err(AlgebraError::ArityMismatch {
                expected: n,
                actual: p.num_vars(),
            });
        }
        limits.check_poly(p, "derived_tor1 input")?;
    }
    check_cancelled("derived_tor1_start")?;

    let gb_i1 = GroebnerBasisField::compute_with_limits(
        i1_gens,
        vars.clone(),
        MonomialOrder::Grevlex,
        zero_coeff.clone(),
        limits,
    )?;
    let gb_i2 = GroebnerBasisField::compute_with_limits(
        i2_gens,
        vars.clone(),
        MonomialOrder::Grevlex,
        zero_coeff.clone(),
        limits,
    )?;

    let mut sum_gens: Vec<Poly<F>> = Vec::with_capacity(i1_gens.len() + i2_gens.len());
    sum_gens.extend(i1_gens.iter().cloned());
    sum_gens.extend(i2_gens.iter().cloned());
    let gb_sum = GroebnerBasisField::compute_with_limits(
        &sum_gens,
        vars.clone(),
        MonomialOrder::Grevlex,
        zero_coeff.clone(),
        limits,
    )?;
    let common_solution_exists = !gb_sum.contains_one();

    // 空生成元の高速路: 零イデアルとの交差・積はともに 0
    if i1_gens.iter().all(Poly::is_zero) || i2_gens.iter().all(Poly::is_zero) {
        return Ok(DerivedTor1Report {
            vars: vars.vars().to_vec(),
            tor1_nonzero: false,
            common_solution_exists,
            intersection_gb_len: 0,
            product_gb_len: 0,
            tor1_witness_polys: Vec::new(),
            verified: true,
            math_clauses: vec![MathClause::AatCh12Thm12Dot9],
        });
    }

    // 1. タグ消去による I_1 \cap I_2 の正確な Gröbner 基底: J = <t*f> + <(1-t)*g> \cap k[vars]
    let ext_vars = vars.prepend_vars(vec!["__tor_t".to_owned()])?;
    let ext_n = ext_vars.len();
    let one_c = zero_coeff.one_like();
    let mut t_poly = Poly::zero(ext_n, zero_coeff.clone());
    t_poly.try_add_term(Monomial::var(ext_n, 0), one_c.clone())?;
    let one_poly = Poly::constant(ext_n, one_c);
    let one_minus_t = one_poly.sub(&t_poly);

    let mut elim_gens = Vec::with_capacity(i1_gens.len() + i2_gens.len());
    for f in i1_gens {
        if !f.is_zero() {
            let lifted = f.lift_vars(1);
            elim_gens.push(t_poly.checked_mul_bounded(&lifted, limits, "tor1 tag t*f")?);
        }
    }
    for g in i2_gens {
        if !g.is_zero() {
            let lifted = g.lift_vars(1);
            elim_gens.push(one_minus_t.checked_mul_bounded(&lifted, limits, "tor1 tag (1-t)*g")?);
        }
    }
    let gb_elim = GroebnerBasisField::compute_with_limits(
        &elim_gens,
        ext_vars,
        MonomialOrder::Lex,
        zero_coeff.clone(),
        limits,
    )?;
    let inter_gens: Vec<Poly<F>> = gb_elim
        .basis_polys()
        .iter()
        .filter_map(|p| p.drop_prefix_vars(1))
        .filter(|p| !p.is_zero())
        .collect();

    // 2. 積イデアル I_1 * I_2 = <f_i * g_j>
    let pair_count = i1_gens.len().saturating_mul(i2_gens.len());
    if pair_count > limits.max_buchberger_pairs {
        return Err(AlgebraError::ResourceLimitExceeded {
            limit_name: "max_buchberger_pairs".to_owned(),
            limit: limits.max_buchberger_pairs as u64,
            observed: pair_count as u64,
            detail: "I_1 * I_2 generator pairs exceeded max_buchberger_pairs".to_owned(),
        });
    }
    let mut prod_gens = Vec::with_capacity(pair_count);
    for f in i1_gens {
        if f.is_zero() {
            continue;
        }
        for g in i2_gens {
            if g.is_zero() {
                continue;
            }
            check_cancelled("derived_tor1_product")?;
            let prod = f.checked_mul_bounded(g, limits, "tor1 product I1*I2")?;
            if !prod.is_zero() {
                prod_gens.push(prod);
            }
        }
    }
    let gb_prod = GroebnerBasisField::compute_with_limits(
        &prod_gens,
        vars.clone(),
        MonomialOrder::Grevlex,
        zero_coeff,
        limits,
    )?;

    // 3. (I_1 \cap I_2) / (I_1 I_2) の非零代表元抽出と独立正規形検算
    let mut witness_polys = Vec::new();
    let mut witness_strs = Vec::new();
    for h in &inter_gens {
        let nf = gb_prod.normal_form_with_limits(h, limits)?;
        if !nf.is_zero() {
            witness_strs.push(nf.display(vars, MonomialOrder::Grevlex));
            witness_polys.push(nf);
        }
    }

    let mut verified = true;
    for w in &witness_polys {
        let m1 = gb_i1.normal_form_with_limits(w, limits)?;
        let m2 = gb_i2.normal_form_with_limits(w, limits)?;
        let mp = gb_prod.normal_form_with_limits(w, limits)?;
        if !m1.is_zero() || !m2.is_zero() || mp.is_zero() {
            verified = false;
            break;
        }
    }

    Ok(DerivedTor1Report {
        vars: vars.vars().to_vec(),
        tor1_nonzero: !witness_polys.is_empty(),
        common_solution_exists,
        intersection_gb_len: inter_gens.len(),
        product_gb_len: gb_prod.basis_polys().len(),
        tor1_witness_polys: witness_strs,
        verified,
        math_clauses: vec![MathClause::AatCh12Thm12Dot9],
    })
}
