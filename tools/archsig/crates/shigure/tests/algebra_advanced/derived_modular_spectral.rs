//! Issue #6933 単体テスト：
//! - モジュラ量子化時の定義域交差増分・値写像降下（例 14.14・命題 14.15・命題 14.16・命題 C.10）
//! - 複数 Law イデアルの導来交差 Tor_1（例 12.10・Koszul 横断交差・F_p）
//! - 線形操作系スペクトル根診断のフレーム不変性・パラメータ付きモノドロミー選択（定理 16.32・例 D.10・三次分解）

use archsig_shigure::algebra::MonomialOrder;
use archsig_shigure::algebra::derived_tor1::analyze_derived_intersection_tor1;
use archsig_shigure::algebra::modular_domain_tor::{
    ModularDomainSpec, analyze_modular_domain_transport,
};
use archsig_shigure::algebra::poly::{Monomial, Poly, VarOrder};
use archsig_shigure::algebra::scalar::{FpElem, Rat, RingCoeff};
use archsig_shigure::algebra::spectral_monodromy::{
    analyze_parametric_monodromy_q, compare_spectral_patches,
};
use archsig_shigure::ir::term::CoeffDomain;
use archsig_shigure::limits::ShigureLimits;
use num_bigint::{BigInt, BigUint};

fn poly_from_terms<C: RingCoeff>(num_vars: usize, terms: Vec<(Monomial, C)>, zero_c: C) -> Poly<C> {
    let mut p = Poly::zero(num_vars, zero_c);
    for (m, c) in terms {
        p.try_add_term(m, c).unwrap();
    }
    p
}

fn zvec(xs: &[i64]) -> Vec<BigInt> {
    xs.iter().map(|&x| BigInt::from(x)).collect()
}

fn r(n: i64) -> Rat {
    Rat::from_int(n)
}

#[test]
fn issue6933_modular_domain_expansion_and_value_descent_examples_14_14_14_15() {
    let limits = ShigureLimits::default();

    // 1. 例 14.14 前半: M = Z^2, U = Z(1,0), V = Z(1,2), S = F_2 -> growth_dim = 1 = tor1_coker_dim
    let ex14_14 = ModularDomainSpec {
        ambient_dim: 2,
        ambient_relations: vec![],
        u_gens: vec![zvec(&[1, 0])],
        v_gens: vec![zvec(&[1, 2])],
        value_map_u: None,
        target_domain: CoeffDomain::Fp(BigUint::from(2u8)),
    };
    let rep1 = analyze_modular_domain_transport(&ex14_14, &limits).unwrap();
    assert!(!rep1.flat_change);
    assert_eq!(rep1.intersection_growth_dim, 1);
    assert_eq!(rep1.tor1_coker_dim, 1);
    assert_eq!(rep1.leaked_witness_vectors, vec![zvec(&[1, 0])]);
    assert!(rep1.verified);

    // 2. 平坦変更 Z -> Q (命題 14.16): 同じ U, V でも増分 0
    let flat_spec = ModularDomainSpec {
        target_domain: CoeffDomain::Q,
        ..ex14_14.clone()
    };
    let rep_flat = analyze_modular_domain_transport(&flat_spec, &limits).unwrap();
    assert!(rep_flat.flat_change);
    assert_eq!(rep_flat.intersection_growth_dim, 0);
    assert_eq!(rep_flat.tor1_coker_dim, 0);
    assert!(rep_flat.value_map_descends);
    assert!(rep_flat.verified);

    // 3. 例 14.14 後半: M = Z/2, U = V = 0, S = F_2 -> M/(U+V) の Tor1 は非零だが差写像が全射ゆえ coker = 0
    let ex14_14_part2 = ModularDomainSpec {
        ambient_dim: 1,
        ambient_relations: vec![zvec(&[2])],
        u_gens: vec![],
        v_gens: vec![],
        value_map_u: None,
        target_domain: CoeffDomain::Fp(BigUint::from(2u8)),
    };
    let rep2 = analyze_modular_domain_transport(&ex14_14_part2, &limits).unwrap();
    assert_eq!(rep2.intersection_growth_dim, 0);
    assert_eq!(rep2.tor1_coker_dim, 0);
    assert!(rep2.verified);

    // 4. 命題 14.15 反例: U = 2Z \subseteq Z, f(2n) = n \in Z, S = F_2 -> 値写像降下失敗
    let prop14_15_fail = ModularDomainSpec {
        ambient_dim: 1,
        ambient_relations: vec![],
        u_gens: vec![zvec(&[2])],
        v_gens: vec![],
        value_map_u: Some(vec![zvec(&[1])]),
        target_domain: CoeffDomain::Fp(BigUint::from(2u8)),
    };
    let rep_vf = analyze_modular_domain_transport(&prop14_15_fail, &limits).unwrap();
    assert!(rep_vf.value_map_checked);
    assert!(!rep_vf.value_map_descends);
    assert!(rep_vf.value_descent_failure.is_some());
    assert!(rep_vf.verified);

    // 5. 命題 14.15 通過: f = i: U -> M (2Z -> Z, 2 |-> 2 = 0 mod 2) -> 一意に降下可能
    let prop14_15_ok = ModularDomainSpec {
        value_map_u: Some(vec![zvec(&[2])]),
        ..prop14_15_fail
    };
    let rep_ok = analyze_modular_domain_transport(&prop14_15_ok, &limits).unwrap();
    assert!(rep_ok.value_map_checked);
    assert!(rep_ok.value_map_descends);
    assert!(rep_ok.verified);
}

#[test]
fn issue6933_derived_intersection_tor1_example_12_10_and_koszul() {
    let limits = ShigureLimits::default();

    // 1. 例 12.10 前半: B = Q[t], I_1 = (t), I_2 = (t) -> 共通解 t=0 ありかつ Tor_1 != 0 (代表元 t)
    let vo_t = VarOrder::new(vec!["t".to_owned()]).unwrap();
    let poly_t = poly_from_terms(
        1,
        vec![(Monomial::from_exps(vec![1]), Rat::one())],
        Rat::zero(),
    );
    let rep1 = analyze_derived_intersection_tor1(
        &vo_t,
        std::slice::from_ref(&poly_t),
        std::slice::from_ref(&poly_t),
        Rat::zero(),
        &limits,
    )
    .unwrap();
    assert!(rep1.tor1_nonzero);
    assert!(rep1.common_solution_exists);
    assert!(rep1.verified);
    assert!(!rep1.tor1_witness_polys.is_empty());

    // 2. 例 12.10 後半 (Koszul 横断交差): B = Q[x, y], I_1 = (x), I_2 = (y) -> I_1 \cap I_2 = (xy) = I_1 I_2 -> Tor_1 = 0
    let vo_xy = VarOrder::new(vec!["x".to_owned(), "y".to_owned()]).unwrap();
    let poly_x = poly_from_terms(
        2,
        vec![(Monomial::from_exps(vec![1, 0]), Rat::one())],
        Rat::zero(),
    );
    let poly_y = poly_from_terms(
        2,
        vec![(Monomial::from_exps(vec![0, 1]), Rat::one())],
        Rat::zero(),
    );
    let rep2 =
        analyze_derived_intersection_tor1(&vo_xy, &[poly_x], &[poly_y], Rat::zero(), &limits)
            .unwrap();
    assert!(!rep2.tor1_nonzero);
    assert!(rep2.common_solution_exists);
    assert!(rep2.verified);

    // 3. F_5 体上での退化共通成分: I_1 = (x^2 - y, z), I_2 = (x^2 - y, z + x) -> x^2 - y \in Tor_1 != 0
    let p5 = BigUint::from(5u8);
    let z5 = FpElem::zero(p5.clone()).unwrap();
    let one5 = FpElem::one(p5).unwrap();
    let vo_xyz = VarOrder::new(vec!["x".into(), "y".into(), "z".into()]).unwrap();
    let f_xy = poly_from_terms(
        3,
        vec![
            (Monomial::from_exps(vec![2, 0, 0]), one5.clone()),
            (Monomial::from_exps(vec![0, 1, 0]), one5.neg_ref()),
        ],
        z5.clone(),
    );
    let g_z = poly_from_terms(
        3,
        vec![(Monomial::from_exps(vec![0, 0, 1]), one5.clone())],
        z5.clone(),
    );
    let g_zx = poly_from_terms(
        3,
        vec![
            (Monomial::from_exps(vec![0, 0, 1]), one5.clone()),
            (Monomial::from_exps(vec![1, 0, 0]), one5),
        ],
        z5.clone(),
    );
    let rep_fp = analyze_derived_intersection_tor1(
        &vo_xyz,
        &[f_xy.clone(), g_z],
        &[f_xy, g_zx],
        z5,
        &limits,
    )
    .unwrap();
    assert!(rep_fp.tor1_nonzero);
    assert!(rep_fp.common_solution_exists);
    assert!(rep_fp.verified);
    assert!(rep_fp.intersection_gb_len >= 1);
    let _ = MonomialOrder::Grevlex;
}

#[test]
fn issue6933_spectral_frame_invariance_and_monodromy_example_d_10() {
    let limits = ShigureLimits::default();

    // 1. 定理 16.32 フレーム変換不変性: A vs P^{-1} A P
    // P = [[1, 1], [0, 1]], P^{-1} = [[1, -1], [0, 1]]
    let a = vec![vec![r(2), r(1)], vec![r(3), r(4)]];
    // P^{-1} A P = [[1,-1],[0,1]] [[2,1],[3,4]] [[1,1],[0,1]] = [[-1,-3],[3,4]] [[1,1],[0,1]] = [[-1,-4],[3,7]]
    let a_conj = vec![vec![r(-1), r(-4)], vec![r(3), r(7)]];
    let rep_match = compare_spectral_patches(std::slice::from_ref(&a), &[a_conj], &limits).unwrap();
    assert!(rep_match.spectra_matched);
    assert!(rep_match.sqfree_matched);
    assert!(rep_match.verified);

    let a_bad = vec![vec![r(1), r(0)], vec![r(0), r(1)]];
    let rep_diff = compare_spectral_patches(&[a], &[a_bad], &limits).unwrap();
    assert!(!rep_diff.spectra_matched);
    assert!(rep_diff.verified);

    // 2. 例 D.10 分裂する 2 根: diag(0, t) -> P(z, t) = z(z - t) -> 大域切断 0, t 存在
    let mat_split = vec![vec![vec![], vec![]], vec![vec![], vec![r(0), r(1)]]];
    let rep_s = analyze_parametric_monodromy_q("t", &mat_split, false, &limits).unwrap();
    assert_eq!(rep_s.separable_degree_z, 2);
    assert!(rep_s.global_mode_selectable);
    assert!(rep_s.all_roots_split);
    assert_eq!(rep_s.global_sections.len(), 2);
    assert!(rep_s.verified);

    // 3. 例 D.10 交換される 2 根: [[0, 1], [t, 0]] -> P(z, t) = z^2 - t -> モノドロミー障害（大域切断 0）
    let mat_swap = vec![vec![vec![], vec![r(1)]], vec![vec![r(0), r(1)], vec![]]];
    let rep_swap = analyze_parametric_monodromy_q("t", &mat_swap, false, &limits).unwrap();
    assert_eq!(rep_swap.separable_degree_z, 2);
    assert!(!rep_swap.global_mode_selectable);
    assert!(!rep_swap.all_roots_split);
    assert!(rep_swap.global_sections.is_empty());
    assert!(rep_swap.verified);

    // 4. 3 次多項式 (d = 3): diag(1, 1 + t, -t) -> Lagrange 補間による全 3 根大域選択 + 重複因子の分離検証
    let mat_cubic = vec![
        vec![vec![r(1)], vec![], vec![]],
        vec![vec![], vec![r(1), r(1)], vec![]],
        vec![vec![], vec![], vec![r(0), r(-1)]],
    ];
    let rep_c = analyze_parametric_monodromy_q("t", &mat_cubic, false, &limits).unwrap();
    assert_eq!(rep_c.separable_degree_z, 3);
    assert!(rep_c.all_roots_split);
    assert_eq!(rep_c.global_sections.len(), 3);
    assert!(rep_c.verified);
}
