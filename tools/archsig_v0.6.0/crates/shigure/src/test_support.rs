//! Shared helper constructors for `archsig-shigure` unit tests.

use crate::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;

pub(crate) fn src(id: &str, kind: OriginKind) -> SourceRef {
    SourceRef::new(id, kind)
}

pub(crate) fn prov_clause(id: &str, clause: MathClause) -> Provenance {
    Provenance::new(vec![src(id, OriginKind::HumanAdopted)], vec![clause])
}

pub(crate) fn sample_prov() -> Provenance {
    Provenance::new(vec![src("src", OriginKind::StaticAnalysis)], vec![])
}

pub(crate) fn q_lit(n: i64) -> ScalarLit {
    ScalarLit::rat(n, 1).expect("denominator 1 is valid")
}

pub(crate) fn q_expr(n: i64) -> PolyExpr {
    PolyExpr::constant(q_lit(n))
}

pub(crate) fn z_lit(n: i64) -> ScalarLit {
    ScalarLit::int(n)
}

pub(crate) fn lit_for(domain: &CoeffDomain, n: i64) -> ScalarLit {
    match domain {
        CoeffDomain::Z => ScalarLit::int(n),
        CoeffDomain::Q => q_lit(n),
        CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::from(n), p.clone()).expect("valid modulus"),
    }
}

pub(crate) fn clit(domain: &CoeffDomain, n: i64) -> PolyExpr {
    match domain {
        CoeffDomain::Z => PolyExpr::int(n),
        CoeffDomain::Q => PolyExpr::rat(n, 1).expect("rat"),
        CoeffDomain::Fp(m) => {
            PolyExpr::Const(ScalarLit::fp(BigInt::from(n), m.clone()).expect("fp"))
        }
    }
}

pub(crate) fn sv(name: &str) -> PolyExpr {
    PolyExpr::StateVar(name.into())
}

pub(crate) fn cz(n: i64) -> PolyExpr {
    PolyExpr::Const(ScalarLit::Z(BigInt::from(n)))
}

pub(crate) fn add(a: PolyExpr, b: PolyExpr) -> PolyExpr {
    PolyExpr::Add(Box::new(a), Box::new(b))
}

pub(crate) fn sub(a: PolyExpr, b: PolyExpr) -> PolyExpr {
    PolyExpr::Sub(Box::new(a), Box::new(b))
}

pub(crate) fn mul(a: PolyExpr, b: PolyExpr) -> PolyExpr {
    PolyExpr::Mul(Box::new(a), Box::new(b))
}

pub(crate) fn pow(a: PolyExpr, e: u32) -> PolyExpr {
    PolyExpr::Pow(Box::new(a), e)
}
