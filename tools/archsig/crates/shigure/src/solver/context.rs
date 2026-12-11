//! SHIGURE solver で共有する多項式・表示ヘルパ。

use crate::algebra::{MonomialOrder, Poly, Rat, RingCoeff, VarOrder};
use crate::ir::presentation::Presentation;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};
use std::collections::BTreeSet;

pub(crate) fn clear_denominators_to_z(polys: &[Poly<Rat>]) -> Vec<Poly<BigInt>> {
    polys
        .iter()
        .map(|p| {
            let mut lcm = BigInt::one();
            for coeff in p.terms().values() {
                lcm = lcm.lcm(coeff.den());
            }
            let mut out = Poly::zero(p.num_vars(), BigInt::zero());
            for (mono, coeff) in p.terms() {
                let scaled = coeff.num() * (&lcm / coeff.den());
                out.add_term(mono.clone(), scaled);
            }
            out
        })
        .collect()
}

pub(crate) fn display_polys<C: RingCoeff>(polys: &[Poly<C>], vars: &VarOrder) -> Vec<String> {
    polys
        .iter()
        .filter(|p| !p.is_zero())
        .map(|p| p.display(vars, MonomialOrder::Grevlex))
        .collect()
}

pub(crate) fn collect_presentation_params(pres: &Presentation) -> BTreeSet<String> {
    let mut params = BTreeSet::new();
    for ph in &pres.phases {
        for l in &ph.state_laws {
            l.polynomial.collect_params(&mut params);
        }
    }
    for op in &pres.operations {
        for dlaw in &op.domain_laws {
            dlaw.polynomial.collect_params(&mut params);
        }
        for expr in op.updates.values() {
            expr.collect_params(&mut params);
        }
    }
    for obs in &pres.observations {
        for expr in &obs.components {
            expr.collect_params(&mut params);
        }
    }
    params
}
