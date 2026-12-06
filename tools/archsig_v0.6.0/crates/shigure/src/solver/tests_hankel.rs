//! AAT 第23章 §23.4（有限ハンケル表からの最小線形実現復元・有界長同型比較）単体テスト。

use crate::convert::{ShigureConverter, ToShigureHankelRealizationTask};
use crate::ir::provenance::MathClause;
use crate::ir::result::{SilenceReason, Verdict};
use crate::limits::{ShigureLimits, with_active_limits};
use crate::solver::solve_hankel_realization_task;
use archsig_common::control::Control;
use archsig_input::definition::check_definitions;
use archsig_input::input::{InputSources, check_inputs};

const DEFS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{
    "semantics": "archsig/0.6.0",
    "namespace": "Ch23T",
    "version": "1",
    "dependencies": [],
    "declarations": []
  }]
}"#;

fn run_law(law_src: &str) -> crate::ir::result::ShigureOutcome {
    let defs = check_definitions(&[("def", DEFS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch23T"].digest.clone();
    let archmap = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch23T","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://mod.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000023"}}],
  "origins": [{{"id":"o1","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/mod.rs","span":[1,10]}}]}}],
  "snapshots": [{{"id":"snap1","origin":"o1","subjects":[],"atoms":[]}}]
}}"#
    );
    let full_law = law_src.replace(
        "USE_VOCAB;",
        &format!("use vocabulary Ch23T version \"1\" digest \"{digest}\";"),
    );
    let inputs = check_inputs(
        InputSources::from_bytes(
            vec![DEFS_JSON.as_bytes().to_vec()],
            full_law.into_bytes(),
            archmap.into_bytes(),
        ),
        &Control::unlimited(),
    )
    .expect("checked inputs");
    let task = ShigureConverter::default()
        .convert_hankel_realization(&inputs)
        .expect("convert");
    solve_hankel_realization_task(&task)
}

#[test]
fn thm_23_10_positive_q_fp3_z_and_two_sort_with_gcd() {
    // 1. Q two-sort cyclic realization (N=2, 2N-1=3)
    let law_2sort = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure hankel_realization TwoSortQ {
    domain Q;
    origin static_analysis "src/h.rs";
    sort A { state_dim 1; input_dim 1; output_dim 1; }
    sort B { state_dim 1; input_dim 1; output_dim 1; }
    op f : A -> B;
    op g : B -> A;
    law gf_id : state A -> A : [g, f] = [];
    hankel_table {
      entry [] : A -> A = [[2]];
      entry [] : B -> B = [[3]];
      entry [f] : A -> B = [[6]];
      entry [g] : B -> A = [[1]];
      entry [g, f] : A -> A = [[2]];
      entry [f, g] : B -> B = [[3]];
      entry [f, g, f] : A -> B = [[6]];
      entry [g, f, g] : B -> A = [[1]];
    }
  }
}"#;
    let out = run_law(law_2sort);
    assert_eq!(out.verdict, Verdict::Established, "{out:?}");
    let syn = out.hankel_realization.unwrap().synthesis.unwrap();
    assert!(syn.condition1_satisfied);
    assert!(syn.condition2_satisfied);
    assert!(syn.condition3_satisfied);
    assert!(syn.reevaluation.matched);
    assert_eq!(syn.table_entries_checked, 8);

    // 2. Z synthesis where no single minor is +-1, only gcd(2, 3) = 1
    let law_z_gcd = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure hankel_realization ZGcd {
    domain Z;
    origin static_analysis "src/h.rs";
    sort S { state_dim 1; input_dim 2; output_dim 1; }
    op e : S -> S;
    law scale2 : state S -> S : [e] = 2 * [];
    hankel_table {
      entry [] : S -> S = [[2, 3]];
      entry [e] : S -> S = [[4, 6]];
    }
  }
}"#;
    let out_z = run_law(law_z_gcd);
    assert_eq!(out_z.verdict, Verdict::Established, "{out_z:?}");
    let syn_z = out_z.hankel_realization.unwrap().synthesis.unwrap();
    assert_eq!(syn_z.reconstructed_sorts[0].snf_diagonals, vec!["1"]);
    assert!(syn_z.reevaluation.matched);

    // 3. Fp(3) synthesis
    let law_fp3 = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure hankel_realization Fp3Syn {
    domain Fp(3);
    origin static_analysis "src/h.rs";
    sort S { state_dim 1; input_dim 1; output_dim 1; }
    op e : S -> S;
    hankel_table {
      entry [] : S -> S = [[2]];
      entry [e] : S -> S = [[1]];
    }
  }
}"#;
    let out_fp = run_law(law_fp3);
    assert_eq!(out_fp.verdict, Verdict::Established);
    let syn_fp = out_fp.hankel_realization.unwrap().synthesis.unwrap();
    assert!(syn_fp.reevaluation.matched);
}

#[test]
fn thm_23_10_refutes_cond1_cond2_and_cond3_independently() {
    // Condition 1 fail: rank 1 < state_dim 2
    let law_c1 = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure hankel_realization C1Fail {
    domain Q;
    origin static_analysis "src/h.rs";
    sort S { state_dim 2; input_dim 1; output_dim 1; }
    op e : S -> S;
    hankel_table {
      entry [] : S -> S = [[1]];
      entry [e] : S -> S = [[1]];
      entry [e, e] : S -> S = [[1]];
      entry [e, e, e] : S -> S = [[1]];
    }
  }
}"#;
    let out_c1 = run_law(law_c1);
    assert_eq!(out_c1.verdict, Verdict::Refuted);
    let syn1 = out_c1.hankel_realization.unwrap().synthesis.unwrap();
    assert!(!syn1.condition1_satisfied);

    // Condition 2 fail (chapter_23.md line 366): H_s = diag(1,0), H_e = diag(0,1)
    let law_c2 = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure hankel_realization C2Fail {
    domain Z;
    origin static_analysis "src/h.rs";
    sort S { state_dim 1; input_dim 2; output_dim 2; }
    op e : S -> S;
    hankel_table {
      entry [] : S -> S = [[1, 0], [0, 0]];
      entry [e] : S -> S = [[0, 0], [0, 1]];
    }
  }
}"#;
    let out_c2 = run_law(law_c2);
    assert_eq!(out_c2.verdict, Verdict::Refuted);
    let syn2 = out_c2.hankel_realization.unwrap().synthesis.unwrap();
    assert!(syn2.condition1_satisfied);
    assert!(!syn2.condition2_satisfied);

    // Condition 3 fail (chapter_23.md line 366): a_empty=1, a_e=1, primitive law T_e = 0
    let law_c3 = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure hankel_realization C3Fail {
    domain Z;
    origin static_analysis "src/h.rs";
    sort S { state_dim 1; input_dim 1; output_dim 1; }
    op e : S -> S;
    law te_zero : state S -> S : [e] = 0;
    hankel_table {
      entry [] : S -> S = [[1]];
      entry [e] : S -> S = [[1]];
    }
  }
}"#;
    let out_c3 = run_law(law_c3);
    assert_eq!(out_c3.verdict, Verdict::Refuted);
    let syn3 = out_c3.hankel_realization.unwrap().synthesis.unwrap();
    assert!(syn3.condition1_satisfied);
    assert!(syn3.condition2_satisfied);
    assert!(!syn3.condition3_satisfied);
}

#[test]
fn thm_23_9_positive_iso_and_ex_23_11_sharpness_n1_n2_n3() {
    // Positive isomorphism under invertible change of basis over Z
    let law_iso = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure hankel_realization IsoZ {
    domain Z;
    origin static_analysis "src/h.rs";
    sort S { state_dim 2; input_dim 1; output_dim 1; }
    op e : S -> S;
    compare_realizations {
      left {
        input S = [[1], [0]];
        output S = [[0, 1]];
        op_matrix e = [[0, 1], [1, 0]];
      }
      right {
        input S = [[1], [2]];
        output S = [[-2, 1]];
        op_matrix e = [[-2, 1], [-3, 2]];
      }
    }
  }
}"#;
    let out_iso = run_law(law_iso);
    assert_eq!(out_iso.verdict, Verdict::Established, "{out_iso:?}");
    let cmp_iso = out_iso.hankel_realization.unwrap().comparison.unwrap();
    assert!(cmp_iso.isomorphic);
    assert_eq!(cmp_iso.agrees_up_to_length, 3);
    assert!(cmp_iso.reevaluation.matched);

    // Example 23.11 sharpness for N = 1, 2, 3
    for n in [1usize, 2, 3] {
        let mut i_rows = Vec::new();
        let mut o_row = Vec::new();
        let mut t0_rows = Vec::new();
        let mut t1_rows = Vec::new();
        for r in 0..n {
            i_rows.push(if r == 0 { "[1]" } else { "[0]" });
            o_row.push(if r + 1 == n { "1" } else { "0" });
            let mut r0 = vec!["0"; n];
            let mut r1 = vec!["0"; n];
            if r > 0 {
                r0[r - 1] = "1";
                r1[r - 1] = "1";
            } else if n > 1 {
                r1[n - 1] = "1";
            }
            if n == 1 {
                r0[0] = "0";
                r1[0] = "1";
            }
            t0_rows.push(format!("[{}]", r0.join(", ")));
            t1_rows.push(format!("[{}]", r1.join(", ")));
        }
        let law_ex = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {{
  USE_VOCAB;
  shigure hankel_realization Ex2311N{n} {{
    domain Z;
    origin static_analysis "src/h.rs";
    sort S {{ state_dim {n}; input_dim 1; output_dim 1; }}
    op e : S -> S;
    compare_realizations {{
      left {{
        input S = [{}];
        output S = [[{}]];
        op_matrix e = [{}];
      }}
      right {{
        input S = [{}];
        output S = [[{}]];
        op_matrix e = [{}];
      }}
    }}
  }}
}}"#,
            i_rows.join(", "),
            o_row.join(", "),
            t0_rows.join(", "),
            i_rows.join(", "),
            o_row.join(", "),
            t1_rows.join(", "),
        );
        let out_ex = run_law(&law_ex);
        assert_eq!(out_ex.verdict, Verdict::Refuted, "N={n}");
        let cmp = out_ex.hankel_realization.unwrap().comparison.unwrap();
        assert!(!cmp.isomorphic, "N={n}");
        assert_eq!(cmp.agrees_up_to_length, 2 * n - 2, "N={n}");
        let sep = cmp.shortest_separating_word.expect("sep word");
        assert_eq!(sep.length, 2 * n - 1, "N={n}");
        assert_eq!(sep.left_value, vec![vec!["0".to_owned()]]);
        assert_eq!(sep.right_value, vec![vec!["1".to_owned()]]);
        assert!(
            out_ex
                .provenance
                .clauses
                .contains(&MathClause::AatCh23Ex23Dot11)
        );
    }
}

#[test]
fn lem_23_8_z_observability_injective_vs_dual_surjective_and_limits() {
    // Z: i=1, o=2 -> observability_injective=true, dual_observability_surjective=false, torsion=["2"]
    let tpl = |dom: &str, out_lit: &str| {
        format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {{
  USE_VOCAB;
  shigure hankel_realization Lem238 {{
    domain {dom};
    origin static_analysis "src/h.rs";
    sort S {{ state_dim 1; input_dim 1; output_dim 1; }}
    minimality_check {{
      input S = [[1]];
      output S = [[{out_lit}]];
    }}
  }}
}}"#
        )
    };
    let out_z = run_law(&tpl("Z", "2"));
    assert_eq!(out_z.verdict, Verdict::Refuted);
    let min_z = out_z.hankel_realization.unwrap().minimality.unwrap();
    assert!(!min_z.all_minimal);
    assert!(min_z.per_sort[0].observability_injective);
    assert!(!min_z.per_sort[0].dual_observability_surjective);
    assert_eq!(min_z.per_sort[0].observability_cokernel_torsion, vec!["2"]);

    let out_q = run_law(&tpl("Q", "2"));
    assert_eq!(out_q.verdict, Verdict::Established);
    let min_q = out_q.hankel_realization.unwrap().minimality.unwrap();
    assert!(min_q.all_minimal);

    let out_fp2 = run_law(&tpl("Fp(2)", "0"));
    assert_eq!(out_fp2.verdict, Verdict::Refuted);
    let min_f2 = out_fp2.hankel_realization.unwrap().minimality.unwrap();
    assert!(!min_f2.per_sort[0].observability_injective);

    // Zero-dim sort paired with state_dim 1 sort + missing table entry + nonlinear + limits
    let law_zero_ns = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure hankel_realization ZeroSort {
    domain Q;
    origin static_analysis "src/h.rs";
    sort A { state_dim 1; input_dim 1; output_dim 1; }
    sort Z0 { state_dim 0; input_dim 0; output_dim 0; }
    minimality_check {
      input A = [[1]];
      output A = [[1]];
      input Z0 = [];
      output Z0 = [];
    }
  }
}"#;
    assert_eq!(run_law(law_zero_ns).verdict, Verdict::Established);

    let law_missing = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure hankel_realization MissingEntry {
    domain Q;
    origin static_analysis "src/h.rs";
    sort S { state_dim 1; input_dim 1; output_dim 1; }
    op e : S -> S;
    hankel_table {
      entry [] : S -> S = [[1]];
    }
  }
}"#;
    assert!(matches!(
        run_law(law_missing).verdict,
        Verdict::Undetermined(SilenceReason::UnobservedDependency { .. })
    ));

    let law_nl = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure hankel_realization NL {
    origin static_analysis "src/h.rs";
    nonlinear_out_of_scope;
    sort S { state_dim 1; input_dim 1; output_dim 1; }
  }
}"#;
    assert!(matches!(
        run_law(law_nl).verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, .. })
            if condition == "unary_linear_operations"
    ));

    let tiny = ShigureLimits {
        max_hankel_words: 1,
        ..ShigureLimits::default()
    };
    let out_lim = with_active_limits(&tiny, || run_law(law_missing));
    assert!(matches!(
        out_lim.verdict,
        Verdict::Undetermined(SilenceReason::ResourceLimitExceeded { ref limit_name, .. })
            if limit_name == "max_hankel_words"
    ));

    // Zero-state Z sort with positive output_dim must still reject nonzero op into it (u2 = I)
    let law_z_zero_out = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure hankel_realization ZZeroOut {
    domain Z;
    origin static_analysis "src/h.rs";
    sort A { state_dim 1; input_dim 1; output_dim 1; }
    sort Z0 { state_dim 0; input_dim 0; output_dim 1; }
    op e : A -> Z0;
    hankel_table {
      entry [] : A -> A = [[1]];
      entry [e] : A -> Z0 = [[5]];
    }
  }
}"#;
    let out_z0 = run_law(law_z_zero_out);
    assert_eq!(out_z0.verdict, Verdict::Refuted);
    let syn_z0 = out_z0.hankel_realization.unwrap().synthesis.unwrap();
    assert!(syn_z0.condition1_satisfied);
    assert!(!syn_z0.condition2_satisfied);

    // minimality_check violating declared laws -> applicability_condition_not_met ("realization_laws_satisfied")
    for dom in ["Q", "Z"] {
        let law_bad_min = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {{
  USE_VOCAB;
  shigure hankel_realization BadMin_{dom} {{
    domain {dom};
    origin static_analysis "src/h.rs";
    sort S {{ state_dim 1; input_dim 1; output_dim 1; }}
    op e : S -> S;
    law te_zero : state S -> S : [e] = 0;
    minimality_check {{
      input S = [[1]];
      output S = [[1]];
      op_matrix e = [[1]];
    }}
  }}
}}"#
        );
        let out_bm = run_law(&law_bad_min);
        assert!(matches!(
            out_bm.verdict,
            Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, .. })
                if condition == "realization_laws_satisfied"
        ));
    }
}
