//! AAT 第11章 §11.12 `open_repair` 計算核の単体テスト。

use crate::ShigureLimits;
use crate::convert::{ShigureConverter, ToShigureOpenRepairTask};
use crate::ir::provenance::MathClause;
use crate::ir::result::{SilenceReason, Verdict};
use crate::limits::with_active_limits;
use crate::solver::solve_open_repair_task;
use archsig_common::control::Control;
use archsig_input::input::{InputSources, check_inputs};

const DEFS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{
    "semantics": "archsig/0.6.0",
    "namespace": "Ch11Test",
    "version": "1",
    "dependencies": [],
    "declarations": [{
      "kind": "entity",
      "name": "Ch11Test.Dummy",
      "meaning": "Dummy entity for Ch.11 unit tests.",
      "parameters": [],
      "fields": [{ "name": "k", "type": "Q", "meaning": "Dummy field." }],
      "alignments": []
    }]
  }]
}"#;

const ARCHMAP_JSON: &str = r#"{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [],
  "sources": [],
  "origins": [],
  "snapshots": []
}"#;

fn run_law(law_src: &str) -> crate::ir::result::ShigureOutcome {
    let inputs = check_inputs(
        InputSources::from_bytes(
            vec![DEFS_JSON.as_bytes().to_vec()],
            law_src.as_bytes().to_vec(),
            ARCHMAP_JSON.as_bytes().to_vec(),
        ),
        &Control::unlimited(),
    )
    .expect("inputs");
    let task = ShigureConverter::default()
        .convert_open_repair(&inputs)
        .expect("convert");
    solve_open_repair_task(&task)
}

#[test]
fn thm11_24_closed_impossibility_and_ambient_pullback_q_and_f3() {
    let law_q = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  shigure open_repair Thm1124Q {
    domain Q;
    origin static_analysis "src/mod_c.rs";
    closed_impossibility {
      kernel_dim 1;
      vertices [u, v, w];
      fixed_vertices [u];
      permission_inclusion = true;
      edge e1: u -> v fixed local_allowed = false ambient_allowed = false;
      edge e2: v -> w candidate local_allowed = false ambient_allowed = false;
      edge e3: u -> w candidate local_allowed = true ambient_allowed = true;
      face f1: [e1, e2] = [e3] defect [0];
      face f2: [e1, e2] = [e3] defect [2];
      ambient_extension {
        extra_vertices [ext_z];
        extra_fixed_vertices [ext_z];
        edge e_ext: w -> ext_z candidate ambient_allowed = true;
        face f_ext: [e1, e2, e_ext] = [e3, e_ext] defect [0];
      }
    }
  }
}
"#;
    let out = run_law(law_q);
    assert_eq!(out.verdict, Verdict::Refuted);
    assert!(
        out.provenance
            .clauses
            .contains(&MathClause::AatCh11Thm11Dot24)
    );
    let ci = out
        .open_repair
        .as_ref()
        .expect("open_repair")
        .closed_impossibility
        .as_ref()
        .expect("ci");
    assert!(ci.impossibility_confirmed);
    assert_eq!(ci.dual_pairing.as_deref(), Some("1"));
    assert_eq!(ci.ambient_pullback_verified, Some(true));
    assert!(ci.reevaluation.matched);

    let law_f3 = law_q.replace("domain Q;", "domain Fp(3);");
    let out_f3 = run_law(&law_f3);
    assert_eq!(out_f3.verdict, Verdict::Refuted);
    let ci_f3 = out_f3
        .open_repair
        .as_ref()
        .expect("open_repair")
        .closed_impossibility
        .as_ref()
        .expect("ci");
    assert!(ci_f3.impossibility_confirmed);
    assert_eq!(ci_f3.dual_pairing.as_deref(), Some("1"));
    assert_eq!(ci_f3.ambient_pullback_verified, Some(true));
}

#[test]
fn thm11_24_permission_inclusion_violation_returns_undetermined() {
    let law = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  shigure open_repair PermFail {
    domain Q;
    origin static_analysis "src/mod_c.rs";
    closed_impossibility {
      kernel_dim 1;
      vertices [u, v];
      fixed_vertices [u];
      edge e1: u -> v candidate local_allowed = false ambient_allowed = true;
      face f1: [e1] = [e1] defect [1];
    }
  }
}
"#;
    let out = run_law(law);
    assert!(matches!(
        out.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, .. })
        if condition == "permission_inclusion"
    ));
}

#[test]
fn cor11_25_f3_shared_equal_pinning_counterexample_and_x_eq_y_leak() {
    // Fp(3): z = y vs z = 2y => equal for both empty(y=0 => {0}) and full
    let law_eq = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  shigure open_repair F3Equal {
    domain Fp(3);
    origin static_analysis "src/u.rs";
    internal_replace {
      shared_vars [z];
      before {
        internal_vars [y];
        internal_candidates [y];
        law l1: z = y;
      }
      after {
        internal_vars [y];
        internal_candidates [y];
        law l2: z = 2 * y;
      }
      scope forbidden {
        before_allowed [];
        after_allowed [];
      }
      scope allowed {
        before_allowed [y];
        after_allowed [y];
      }
    }
  }
}
"#;
    let out_eq = run_law(law_eq);
    assert_eq!(out_eq.verdict, Verdict::Established);
    let ir_eq = out_eq
        .open_repair
        .expect("detail")
        .internal_replace
        .expect("ir");
    assert!(ir_eq.all_shared_relations_equal);
    assert_eq!(ir_eq.groupoid_equivalent, None);
    assert!(
        !out_eq
            .provenance
            .clauses
            .contains(&MathClause::AatCh11Thm11Dot12)
    );

    // Unequal => pinning counterexample
    let law_diff = law_eq.replace("law l2: z = 2 * y;", "law l2: z = y - 1;");
    let out_diff = run_law(&law_diff);
    assert_eq!(out_diff.verdict, Verdict::Refuted);
    let ir_diff = out_diff
        .open_repair
        .expect("detail")
        .internal_replace
        .expect("ir");
    assert!(!ir_diff.all_shared_relations_equal);
    assert!(ir_diff.scope_results[0].pinning_counterexample.is_some());
    assert!(ir_diff.reevaluation.matched);

    // x = y omitted from shared_vars => closed cover failure
    let law_leak = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  shigure open_repair BoundaryLeak {
    domain Q;
    origin static_analysis "src/u.rs";
    internal_replace {
      shared_vars [w];
      external_vars [ext_y];
      before {
        internal_vars [x];
        law l1: x = ext_y;
      }
      after {
        internal_vars [x];
        law l2: x = 0;
      }
    }
  }
}
"#;
    let out_leak = run_law(law_leak);
    assert!(matches!(
        out_leak.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, .. })
        if condition == "closed_cover_law_dependency"
    ));
    let bc = out_leak
        .open_repair
        .expect("detail")
        .internal_replace
        .expect("ir")
        .boundary_counterexample
        .expect("bc");
    assert_eq!(bc.leaked_external_vars, vec!["ext_y"]);
}

#[test]
fn thm11_12_subdivision_and_thm11_9_strict_iso_and_limits() {
    let law_sub = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  shigure open_repair SubCase {
    domain Q;
    origin static_analysis "src/sub.rs";
    internal_replace {
      shared_vars [z];
      before {
        internal_vars [e];
        law l1: z = e;
      }
      after {
        internal_vars [e1, e2];
        law l2: z = e2 + 2 * e1;
      }
      subdivision {
        replaced_edge e;
        split_edges [e1, e2];
        transport_factor 2;
        new_vertex_fixed = false;
      }
    }
  }
}
"#;
    let out_sub = run_law(law_sub);
    assert_eq!(out_sub.verdict, Verdict::Established);
    let ir_sub = out_sub
        .open_repair
        .expect("d")
        .internal_replace
        .expect("ir");
    assert_eq!(ir_sub.subdivision_verified, Some(true));
    assert_eq!(ir_sub.groupoid_equivalent, Some(true));
    assert!(
        out_sub
            .provenance
            .clauses
            .contains(&MathClause::AatCh11Thm11Dot12)
    );
    assert!(
        out_sub
            .provenance
            .clauses
            .contains(&MathClause::AatCh11Thm11Dot9)
    );

    let law_fixed = law_sub.replace("new_vertex_fixed = false;", "new_vertex_fixed = true;");
    let out_fixed = run_law(&law_fixed);
    assert_eq!(out_fixed.verdict, Verdict::Refuted);
    let ir_fixed = out_fixed
        .open_repair
        .expect("d")
        .internal_replace
        .expect("ir");
    assert_eq!(ir_fixed.subdivision_verified, Some(false));
    assert_eq!(ir_fixed.groupoid_equivalent, Some(false));

    let law_iso = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  shigure open_repair IsoCase {
    domain Q;
    origin static_analysis "src/iso.rs";
    internal_replace {
      shared_vars [z];
      before {
        internal_vars [y];
        law l1: z = y;
      }
      after {
        internal_vars [w];
        law l2: z = w + 1;
      }
      strict_iso {
        forward {
          w = y - 1;
        }
        backward {
          y = w + 1;
        }
      }
    }
  }
}
"#;
    let out_iso = run_law(law_iso);
    assert_eq!(out_iso.verdict, Verdict::Established);
    let ir_iso = out_iso
        .open_repair
        .expect("d")
        .internal_replace
        .expect("ir");
    assert_eq!(ir_iso.strict_iso_verified, Some(true));
    assert_eq!(ir_iso.groupoid_equivalent, Some(true));

    // P1 regression 1: strict_iso mutating shared boundary var z must be refuted
    let law_iso_bad_shared = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  shigure open_repair IsoBadShared {
    domain Q;
    origin static_analysis "src/iso.rs";
    internal_replace {
      shared_vars [z];
      before { internal_vars [y]; law l1: z = y; }
      after { internal_vars [w]; law l2: z = w; }
      strict_iso {
        forward { z = 2 * z + 1; w = y; }
        backward { z = 0; y = w; }
      }
    }
  }
}
"#;
    let out_iso_bad = run_law(law_iso_bad_shared);
    assert_eq!(out_iso_bad.verdict, Verdict::Refuted);
    let ir_iso_bad = out_iso_bad
        .open_repair
        .expect("d")
        .internal_replace
        .expect("ir");
    assert_eq!(ir_iso_bad.strict_iso_verified, Some(false));
    assert_eq!(ir_iso_bad.groupoid_equivalent, Some(false));

    // P1 regression 2: subdivision with mismatched scope candidate permissions must be refuted
    let law_sub_bad_scope = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  shigure open_repair SubBadScope {
    domain Q;
    origin static_analysis "src/sub.rs";
    internal_replace {
      shared_vars [];
      before { internal_vars [e, c]; internal_candidates [c]; law l1: e = c; }
      after { internal_vars [e1, e2, c]; internal_candidates [c]; law l2: e2 + e1 = c; }
      scope mismatched { before_allowed [c]; after_allowed []; }
      subdivision {
        replaced_edge e;
        split_edges [e1, e2];
        transport_factor 1;
        new_vertex_fixed = false;
      }
    }
  }
}
"#;
    let out_sub_bad = run_law(law_sub_bad_scope);
    assert_eq!(out_sub_bad.verdict, Verdict::Refuted);
    let ir_sub_bad = out_sub_bad
        .open_repair
        .expect("d")
        .internal_replace
        .expect("ir");
    assert_eq!(ir_sub_bad.subdivision_verified, Some(false));
    assert_eq!(ir_sub_bad.groupoid_equivalent, Some(false));

    // P2 regression 3+4: locally consistent closed_impossibility with singular ambient_extension transport
    // returns Undetermined and records ApplicabilityCheck failed for invertible_kernel_transport
    let law_amb_singular = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  shigure open_repair AmbSing {
    domain Q;
    origin static_analysis "src/ci.rs";
    closed_impossibility {
      kernel_dim 1;
      vertices [u, v];
      edge e1: u -> v candidate local_allowed = true ambient_allowed = true;
      face f1: [e1] = [e1] defect [0];
      ambient_extension {
        extra_vertices [w];
        edge e2: v -> w candidate ambient_allowed = true transport [[0]];
      }
    }
  }
}
"#;
    let out_amb_sing = run_law(law_amb_singular);
    assert!(matches!(
        out_amb_sing.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, .. })
            if condition == "invertible_kernel_transport"
    ));
    assert!(
        out_amb_sing
            .applicability
            .iter()
            .any(|c| c.condition == "invertible_kernel_transport" && !c.satisfied)
    );

    // Round 2 P1 regression: 0-var vs 1-var strict_iso dimension mismatch must be refuted
    for (name, before_vars, after_vars, fwd_body, bwd_body) in [
        ("IsoDim0to1", "[]", "[w]", "w = 0;", ""),
        ("IsoDim1to0", "[y]", "[]", "", "y = 0;"),
    ] {
        let law_dim = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {{
  shigure open_repair {name} {{
    domain Fp(3);
    origin static_analysis "src/iso.rs";
    internal_replace {{
      shared_vars [];
      before {{ internal_vars {before_vars}; }}
      after {{ internal_vars {after_vars}; }}
      strict_iso {{
        forward {{ {fwd_body} }}
        backward {{ {bwd_body} }}
      }}
    }}
  }}
}}
"#
        );
        let out_dim = run_law(&law_dim);
        assert_eq!(out_dim.verdict, Verdict::Refuted, "{name}");
        let ir_dim = out_dim
            .open_repair
            .expect("d")
            .internal_replace
            .expect("ir");
        assert_eq!(ir_dim.strict_iso_verified, Some(false), "{name}");
        assert_eq!(ir_dim.groupoid_equivalent, Some(false), "{name}");
    }

    let inputs = check_inputs(
        InputSources::from_bytes(
            vec![DEFS_JSON.as_bytes().to_vec()],
            law_iso.as_bytes().to_vec(),
            ARCHMAP_JSON.as_bytes().to_vec(),
        ),
        &Control::unlimited(),
    )
    .expect("inputs");
    let task = ShigureConverter::default()
        .convert_open_repair(&inputs)
        .expect("convert");
    let tiny = ShigureLimits {
        max_open_repair_cells: 1,
        ..ShigureLimits::default()
    };
    let out_lim = with_active_limits(&tiny, || solve_open_repair_task(&task));
    assert!(matches!(
        out_lim.verdict,
        Verdict::Undetermined(SilenceReason::ResourceLimitExceeded { .. })
    ));
}
