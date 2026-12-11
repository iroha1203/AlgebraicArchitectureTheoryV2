//! SHIGURE 代数核（Gröbner / Lex 消去 / Rabinowitsch / SNF）代表題材ベンチマーク。
//! 実行例:
//!   cargo build --release -p archsig-shigure --example bench_algebra
//!   /usr/bin/time -l ./target/release/examples/bench_algebra [groebner|snf|all]

use archsig_shigure::algebra::{
    ExprBindings, GroebnerBasis, MonomialOrder, Poly, Rat, SnfFactorizationQ, SnfFactorizationZ,
    VarOrder, rabinowitsch_solve,
};
use archsig_shigure::ir::term::PolyExpr;
use num_bigint::BigInt;
use std::time::Instant;

fn pq(expr: &PolyExpr, vars: &VarOrder) -> Poly<Rat> {
    Poly::from_expr_q(expr, &ExprBindings::params_only(vars)).expect("valid PolyExpr")
}

fn bench_groebner() {
    let t0 = Instant::now();

    // 1. Cyclic-4 in Q[x, y, z, w] (Grevlex, basis-only)
    let vars_c4 = VarOrder::new(vec!["x".into(), "y".into(), "z".into(), "w".into()]).unwrap();
    let (x, y, z, w) = (
        PolyExpr::param("x"),
        PolyExpr::param("y"),
        PolyExpr::param("z"),
        PolyExpr::param("w"),
    );
    let c4 = vec![
        pq(&(x.clone() + y.clone() + z.clone() + w.clone()), &vars_c4),
        pq(
            &(x.clone() * y.clone()
                + y.clone() * z.clone()
                + z.clone() * w.clone()
                + w.clone() * x.clone()),
            &vars_c4,
        ),
        pq(
            &(x.clone() * y.clone() * z.clone()
                + y.clone() * z.clone() * w.clone()
                + z.clone() * w.clone() * x.clone()
                + w.clone() * x.clone() * y.clone()),
            &vars_c4,
        ),
        pq(
            &(x.clone() * y.clone() * z.clone() * w.clone() - PolyExpr::int(1)),
            &vars_c4,
        ),
    ];
    let t_c4 = Instant::now();
    let mut c4_len = 0;
    for _ in 0..200 {
        let gb = GroebnerBasis::compute(&c4, vars_c4.clone(), MonomialOrder::Grevlex).unwrap();
        c4_len = gb.basis_polys().len();
    }
    let dt_c4 = t_c4.elapsed().as_secs_f64() * 1000.0;

    // 2. Katsura-4 in Q[u0, u1, u2, u3] (Grevlex, basis-only)
    let vars_k4 = VarOrder::new(vec!["u0".into(), "u1".into(), "u2".into(), "u3".into()]).unwrap();
    let (u0, u1, u2, u3) = (
        PolyExpr::param("u0"),
        PolyExpr::param("u1"),
        PolyExpr::param("u2"),
        PolyExpr::param("u3"),
    );
    let two = || PolyExpr::int(2);
    let k4 = vec![
        pq(
            &(u0.clone() + two() * u1.clone() + two() * u2.clone() + two() * u3.clone()
                - PolyExpr::int(1)),
            &vars_k4,
        ),
        pq(
            &(PolyExpr::pow(u0.clone(), 2)
                + two() * PolyExpr::pow(u1.clone(), 2)
                + two() * PolyExpr::pow(u2.clone(), 2)
                + two() * PolyExpr::pow(u3.clone(), 2)
                - u0.clone()),
            &vars_k4,
        ),
        pq(
            &(two() * u0.clone() * u1.clone()
                + two() * u1.clone() * u2.clone()
                + two() * u2.clone() * u3.clone()
                - u1.clone()),
            &vars_k4,
        ),
        pq(
            &(two() * u0 * u2.clone() + PolyExpr::pow(u1, 2) + two() * PolyExpr::param("u1") * u3
                - u2),
            &vars_k4,
        ),
    ];
    let t_k4 = Instant::now();
    let mut k4_len = 0;
    for _ in 0..100 {
        let gb = GroebnerBasis::compute(&k4, vars_k4.clone(), MonomialOrder::Grevlex).unwrap();
        k4_len = gb.basis_polys().len();
    }
    let dt_k4 = t_k4.elapsed().as_secs_f64() * 1000.0;

    // 3. 5-variable Lex Rabinowitsch elimination (non-empty + empty witness)
    let vars_r = VarOrder::new(vec![
        "a".into(),
        "b".into(),
        "c".into(),
        "d".into(),
        "e".into(),
    ])
    .unwrap();
    let (pa, pb, pc, pd, pe) = (
        PolyExpr::param("a"),
        PolyExpr::param("b"),
        PolyExpr::param("c"),
        PolyExpr::param("d"),
        PolyExpr::param("e"),
    );
    let eqs_nonempty = vec![
        pq(&(PolyExpr::pow(pa.clone(), 2) - pb.clone()), &vars_r),
        pq(&(pa.clone() * pb.clone() - pc.clone()), &vars_r),
        pq(&(pb.clone() * pc.clone() - pd.clone()), &vars_r),
        pq(&(pd.clone() - pe.clone() - PolyExpr::int(1)), &vars_r),
    ];
    let invs_nonempty = vec![pq(&(pa.clone() + PolyExpr::int(1)), &vars_r)];
    let eqs_empty = vec![
        pq(&(PolyExpr::pow(pa.clone(), 2) + PolyExpr::int(1)), &vars_r),
        pq(&(pa.clone() * pb.clone() - PolyExpr::int(1)), &vars_r),
        pq(&(pc - pd), &vars_r),
        pq(&(PolyExpr::pow(pa.clone(), 2) + PolyExpr::int(2)), &vars_r),
    ];
    let invs_empty = vec![pq(&(pb * pe), &vars_r)];
    let t_rab = Instant::now();
    for _ in 0..100 {
        let r1 = rabinowitsch_solve(&eqs_nonempty, &invs_nonempty, &vars_r).unwrap();
        assert!(!r1.is_empty_over_closure);
        let r2 = rabinowitsch_solve(&eqs_empty, &invs_empty, &vars_r).unwrap();
        assert!(r2.is_empty_over_closure);
        assert!(r2.empty_witness.as_ref().is_some_and(|w| w.verified));
    }
    let dt_rab = t_rab.elapsed().as_secs_f64() * 1000.0;

    // 4. Tracked membership witness over Cyclic-4 Grevlex (x*y*z*w - 1 is in ideal -> e.g. x^2 - y^2 * ... wait use guaranteed member: s-poly combination)
    let t_mem = Instant::now();
    let target = c4[0].mul(&c4[1]).add(&c4[2]).add(&c4[3]);
    let gb_w = GroebnerBasis::compute(&c4, vars_c4.clone(), MonomialOrder::Grevlex).unwrap();
    let mem = gb_w.membership(&target).unwrap();
    assert!(mem.is_member && mem.verified);
    let dt_mem = t_mem.elapsed().as_secs_f64() * 1000.0;

    println!(
        "groebner: cyclic4(x200)={dt_c4:.2}ms(len={c4_len}) katsura4(x100)={dt_k4:.2}ms(len={k4_len}) rab(x100)={dt_rab:.2}ms witness={dt_mem:.2}ms total={:.2}ms",
        t0.elapsed().as_secs_f64() * 1000.0
    );
}

fn bench_snf() {
    let t0 = Instant::now();

    // 1. Deterministic 18x18 dense integer matrix (torsion + full-rank mix)
    let n1 = 18usize;
    let m1: Vec<Vec<BigInt>> = (0..n1)
        .map(|i| {
            (0..n1)
                .map(|j| {
                    let v = (((i + 1) * (j + 2) * 7 + i * 3 + j) % 13) as i64 - 6;
                    BigInt::from(if i == j { v + 5 } else { v })
                })
                .collect()
        })
        .collect();
    let t_z1 = Instant::now();
    let mut r1 = 0;
    for _ in 0..30 {
        let snf = SnfFactorizationZ::compute(&m1, n1).unwrap();
        assert!(snf.umv_verified && snf.unimodular_verified && snf.divisibility_verified);
        r1 = snf.rank;
    }
    let dt_z1 = t_z1.elapsed().as_secs_f64() * 1000.0;

    // 2. Scrambled 20x20 torsion integer matrix (via unimodular row/col shears on diag(1,2,6,12,...))
    let n2 = 20usize;
    let mut m2: Vec<Vec<BigInt>> = vec![vec![BigInt::from(0); n2]; n2];
    for (i, row) in m2.iter_mut().enumerate().take(n2 - 2) {
        let d = match i % 4 {
            0 => 1,
            1 => 2,
            2 => 6,
            _ => 12,
        };
        row[i] = BigInt::from(d);
    }
    for i in 0..n2 {
        let j = (i + 3) % n2;
        if i != j {
            let rj = m2[j].clone();
            for c in 0..n2 {
                m2[i][c] += BigInt::from(2) * &rj[c];
            }
            for r in &mut m2 {
                let rc = r[i].clone();
                r[j] -= BigInt::from(3) * &rc;
            }
        }
    }
    let t_z2 = Instant::now();
    let mut tor_cnt = 0;
    for _ in 0..30 {
        let snf = SnfFactorizationZ::compute(&m2, n2).unwrap();
        assert!(snf.umv_verified && snf.unimodular_verified && snf.divisibility_verified);
        tor_cnt = snf.cokernel_torsion.len();
    }
    let dt_z2 = t_z2.elapsed().as_secs_f64() * 1000.0;

    // 3. Deterministic 16x16 rational matrix
    let n3 = 16usize;
    let m3: Vec<Vec<Rat>> = (0..n3)
        .map(|i| {
            (0..n3)
                .map(|j| {
                    let num = (((i + 2) * (j + 1) * 5 + i) % 11) as i64 - 5;
                    let val = if i == j { num + 4 } else { num };
                    Rat::new(BigInt::from(val), BigInt::from(1 + ((i + j) % 3) as i64)).unwrap()
                })
                .collect()
        })
        .collect();
    let t_q = Instant::now();
    let mut rq = 0;
    for _ in 0..30 {
        let snf_q = SnfFactorizationQ::compute(&m3, n3).unwrap();
        assert!(snf_q.umv_verified && snf_q.invertible_verified);
        rq = snf_q.rank;
    }
    let dt_q = t_q.elapsed().as_secs_f64() * 1000.0;

    println!(
        "snf: z18(x30)={dt_z1:.2}ms(rank={r1}) z20_scrambled(x30)={dt_z2:.2}ms(tor={tor_cnt}) q16(x30)={dt_q:.2}ms(rank={rq}) total={:.2}ms",
        t0.elapsed().as_secs_f64() * 1000.0
    );
}

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_else(|| "all".to_owned());
    match mode.as_str() {
        "groebner" => bench_groebner(),
        "snf" => bench_snf(),
        _ => {
            bench_groebner();
            bench_snf();
        }
    }
}
