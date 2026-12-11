use super::{AssembleStatus, assemble_snapshots};
use archsig_ir::{UndeterminedCode, lower_bundle};
use archsig_lang::test_support::check_inline;

#[test]
fn assemble_snapshots_three_teams_join_conflict_and_disjoint() {
    let schema = r#"
schema S version 1 {
  entity Node "ノード" {
    weight: Z "重み";
    region: Text "地域";
  }
}
"#;
    let law_ok = r#"
law L using S {
  expose obs_a(n: Node) {
    reads n.region, n.weight;
  }
  expose obs_b(n: Node) {
    reads n.region;
  }
  correspondence glue(a: Node -> b: Node) {
    map a.region -> b.region;
  }
}
"#;
    let map_ok = r#"
archmap M using S {
  origin o1 observed via static_analysis @ "t1.rs:1-2";
  origin o2 observed via static_analysis @ "t2.rs:1-2";
  origin o3 observed via static_analysis @ "t3.rs:1-2";
  snapshot t1 by o1 {
    subject n1: Node {
      region = "ap-east";
      weight = 10;
    }
  }
  snapshot t2 by o2 {
    subject n2: Node {
      region = "ap-east";
    }
  }
  snapshot t3 by o3 {
    subject n3: Node {
      region = "ap-east";
      weight = 10;
    }
  }
}
"#;
    let ir_ok = lower_bundle(&check_inline(schema, law_ok, map_ok), None).unwrap();
    let out_ok = assemble_snapshots(
        &ir_ok,
        &["t1".to_owned(), "t2".to_owned(), "t3".to_owned()],
        &["L.glue".to_owned()],
        &[("Node.region".to_owned(), "Node.region".to_owned())],
        None,
    )
    .unwrap();
    match &out_ok.status {
        AssembleStatus::Established {
            equivalence_classes,
            cech_overlap_count,
            ..
        } => {
            assert_eq!(equivalence_classes.len(), 1);
            assert_eq!(equivalence_classes[0].len(), 3);
            assert!(*cech_overlap_count >= 1);
        }
        other => panic!("expected AssembleStatus::Established, got {other:?}"),
    }

    // Conflicting value across --join key -> Refuted with source location
    let map_conflict = r#"
archmap M using S {
  origin o1 observed via static_analysis @ "t1.rs:1-2";
  origin o2 observed via static_analysis @ "t2.rs:1-2";
  snapshot t1 by o1 {
    subject n1: Node {
      region = "ap-east";
      weight = 10;
    }
  }
  snapshot t2 by o2 {
    subject n2: Node {
      region = "ap-east";
      weight = 99;
    }
  }
}
"#;
    let ir_conflict = lower_bundle(&check_inline(schema, law_ok, map_conflict), None).unwrap();
    let out_conflict = assemble_snapshots(
        &ir_conflict,
        &["t1".to_owned(), "t2".to_owned()],
        &["L.glue".to_owned()],
        &[("Node.region".to_owned(), "Node.region".to_owned())],
        None,
    )
    .unwrap();
    match &out_conflict.status {
        AssembleStatus::Refuted {
            conflicts,
            locations,
        } => {
            assert!(!conflicts.is_empty());
            assert!(!locations.is_empty());
        }
        other => panic!("expected AssembleStatus::Refuted, got {other:?}"),
    }

    // Disjoint without shared --join keys -> Undetermined(VisibilityInsufficient)
    let map_disjoint = r#"
archmap M using S {
  origin o1 observed via static_analysis @ "t1.rs:1-2";
  origin o2 observed via static_analysis @ "t2.rs:1-2";
  snapshot t1 by o1 {
    subject n1: Node {
      region = "ap-east";
      weight = 10;
    }
  }
  snapshot t2 by o2 {
    subject n2: Node {
      region = "us-west";
      weight = 20;
    }
  }
}
"#;
    let ir_disjoint = lower_bundle(&check_inline(schema, law_ok, map_disjoint), None).unwrap();
    let out_disjoint = assemble_snapshots(
        &ir_disjoint,
        &["t1".to_owned(), "t2".to_owned()],
        &["L.glue".to_owned()],
        &[],
        None,
    )
    .unwrap();
    match &out_disjoint.status {
        AssembleStatus::Undetermined { code, .. } => {
            assert_eq!(*code, UndeterminedCode::VisibilityInsufficient);
        }
        other => panic!("expected AssembleStatus::Undetermined, got {other:?}"),
    }
}
