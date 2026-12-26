//! v0.6.1 Group C（AC7・AC8）回帰テスト。

use crate::common::{TRes, TempWs, cli, parse_env};
use archsig_ir::{Verdict, WireJson, parse_wire_json};
use std::collections::BTreeSet;
use std::fs;

fn load_evidence(ws: &TempWs, env: &archsig_ir::ResponseEnvelope) -> WireJson {
    let ev_rel = env
        .evidence_ref
        .as_deref()
        .expect("expected evidence_ref on envelope");
    let raw = fs::read(ws.root.join(ev_rel)).expect("read evidence doc");
    parse_wire_json(&raw).expect("parse evidence json")
}

fn jget<'a>(v: &'a WireJson, key: &str) -> Option<&'a WireJson> {
    match v {
        WireJson::Obj(m) => m.get(key),
        _ => None,
    }
}

fn jstr(v: &WireJson) -> Option<&str> {
    match v {
        WireJson::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

fn jbool(v: &WireJson) -> Option<bool> {
    match v {
        WireJson::Bool(b) => Some(*b),
        _ => None,
    }
}

fn jnat(v: &WireJson) -> Option<u64> {
    match v {
        WireJson::Nat(n) => Some(*n),
        WireJson::Int(i) if *i >= 0 => Some(*i as u64),
        _ => None,
    }
}

/// AC7(1): Issue #6249 A案 — 有界整数・差分不等式の全解列挙（406解・非一意・上限3唯一解(1,2)・上限2空・負閉路・BigInt・無界undetermined）。
#[test]
fn ac7_1_issue6249_bounded_int_difference_solver() -> TRes {
    let ws = TempWs::new("ac7_6249")?;
    let schema = r#"
schema InitOrder version 1 {
  entity Order "init" {
    x: Z "first";
    y: Z "second";
    cap: Z "upper exclusive bound";
  }
}
"#;
    let law = r#"
law OrderLaw using InitOrder {
  invariant required valid_order(o: Order) {
    1 <= o.x and o.x < o.y and o.y < o.cap
  }
  change pick_order(o: Order, nx: Z, ny: Z) {
    allow o.x = nx cost 1;
    allow o.y = ny cost 1;
    fix o.cap;
  }
}
"#;
    ws.write("init.atoms", schema)?;
    ws.write("init.law", law)?;

    // 1. cap = 30 => 1 <= x < y < 30 => C(29, 2) = 406 解、非一意、CandidateSpace と SolutionSet 分離、全件再評価済み
    ws.write(
        "m30.archmap",
        r#"
archmap M30 using InitOrder {
  origin spec specification via static_analysis note "6249";
  snapshot s0 by spec {
    subject o: Order { x = 0; y = 0; cap = 30; }
  }
}
"#,
    )?;
    // 1a. デフォルト上限 (max_enum_points=256) では 406 解超過で resource_limit_exceeded (exit 2)
    let out30_lim = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "init.atoms",
            "--law",
            "init.law",
            "--map",
            "m30.archmap",
            "--snapshot",
            "s0",
            "--change",
            "pick_order",
            "--no-cache",
        ],
    );
    assert_eq!(out30_lim.exit_code, 2, "stdout={}", out30_lim.stdout);
    let env30_lim = parse_env(&out30_lim)?;
    assert_eq!(env30_lim.verdict, Verdict::Undetermined);
    assert!(
        env30_lim
            .findings
            .iter()
            .any(|f| f.code.as_str() == "resource_limit_exceeded"),
        "expected resource_limit_exceeded finding: {:?}",
        env30_lim.findings
    );

    // 1b. --limit max_enum_points=1024 で全 406 解を列挙・全件再評価
    let out30 = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "init.atoms",
            "--law",
            "init.law",
            "--map",
            "m30.archmap",
            "--snapshot",
            "s0",
            "--change",
            "pick_order",
            "--limit",
            "max_enum_points=1024",
            "--no-cache",
            "--full-evidence",
        ],
    );
    assert_eq!(
        out30.exit_code, 0,
        "stderr={}, stdout={}",
        out30.stderr, out30.stdout
    );
    let env30 = parse_env(&out30)?;
    assert_eq!(env30.verdict, Verdict::Established);
    let ev30 = load_evidence(&ws, &env30);
    let cert30 = jget(&ev30, "certificates")
        .and_then(|c| jget(c, "bounded_int_difference"))
        .expect("bounded_int_difference certificate");
    assert_eq!(
        jget(cert30, "candidate_space").and_then(jstr),
        Some("Z^2"),
        "CandidateSpace must remain Z^2, not conflated with SolutionSet: {cert30:?}"
    );
    assert_eq!(
        jget(cert30, "solution_set_cardinality").and_then(jnat),
        Some(406)
    );
    assert_eq!(jget(cert30, "unique_solution").and_then(jbool), Some(false));
    assert_eq!(
        jget(cert30, "all_solutions_verified").and_then(jbool),
        Some(true)
    );
    assert!(
        !env30.candidates.is_empty(),
        "candidates must be populated for cap=30"
    );

    // 2. cap = 3 => 1 <= x < y < 3 => 唯一解 (x=1, y=2)
    ws.write(
        "m3.archmap",
        r#"
archmap M3 using InitOrder {
  origin spec specification via static_analysis note "6249";
  snapshot s0 by spec {
    subject o: Order { x = 0; y = 0; cap = 3; }
  }
}
"#,
    )?;
    let out3 = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "init.atoms",
            "--law",
            "init.law",
            "--map",
            "m3.archmap",
            "--snapshot",
            "s0",
            "--change",
            "pick_order",
            "--no-cache",
            "--full-evidence",
        ],
    );
    assert_eq!(out3.exit_code, 0, "stderr={}", out3.stderr);
    let env3 = parse_env(&out3)?;
    assert_eq!(env3.verdict, Verdict::Established);
    assert_eq!(env3.candidates.len(), 1);
    let ev3 = load_evidence(&ws, &env3);
    let cert3 = jget(&ev3, "certificates")
        .and_then(|c| jget(c, "bounded_int_difference"))
        .expect("bounded_int_difference certificate");
    assert_eq!(
        jget(cert3, "solution_set_cardinality").and_then(jnat),
        Some(1)
    );
    assert_eq!(jget(cert3, "unique_solution").and_then(jbool), Some(true));
    let p_assign =
        jget(&env3.candidates[0].payload, "param_assignments").expect("param_assignments");
    assert_eq!(jget(p_assign, "nx").and_then(jstr), Some("1"));
    assert_eq!(jget(p_assign, "ny").and_then(jstr), Some("2"));

    // 3. cap = 2 => 1 <= x < y < 2 => 解集合空 (Refuted, exit 1)
    ws.write(
        "m2.archmap",
        r#"
archmap M2 using InitOrder {
  origin spec specification via static_analysis note "6249";
  snapshot s0 by spec {
    subject o: Order { x = 0; y = 0; cap = 2; }
  }
}
"#,
    )?;
    let out2 = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "init.atoms",
            "--law",
            "init.law",
            "--map",
            "m2.archmap",
            "--snapshot",
            "s0",
            "--change",
            "pick_order",
            "--no-cache",
        ],
    );
    assert_eq!(out2.exit_code, 1, "expected exit 1, stdout={}", out2.stdout);
    let env2 = parse_env(&out2)?;
    assert_eq!(env2.verdict, Verdict::Refuted);

    // 4. 負閉路（単変数上下限なしでも差分矛盾を反証）
    let cyc_schema = r#"
schema CycS version 1 {
  entity Tri "t" { a: Z "a"; b: Z "b"; c: Z "c"; }
}
"#;
    let cyc_law = r#"
law CycL using CycS {
  invariant required cyc(t: Tri) {
    t.a < t.b and t.b < t.c and t.c < t.a
  }
  change pick(t: Tri, a: Z, b: Z, c: Z) {
    allow t.a = a cost 1;
    allow t.b = b cost 1;
    allow t.c = c cost 1;
  }
}
"#;
    let cyc_map = r#"
archmap CycM using CycS {
  origin o specification via static_analysis note "cyc";
  snapshot s0 by o { subject t: Tri { a = 0; b = 0; c = 0; } }
}
"#;
    ws.write("cyc.atoms", cyc_schema)?;
    ws.write("cyc.law", cyc_law)?;
    ws.write("cyc.archmap", cyc_map)?;
    let out_cyc = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "cyc.atoms",
            "--law",
            "cyc.law",
            "--map",
            "cyc.archmap",
            "--snapshot",
            "s0",
            "--change",
            "pick",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_cyc.exit_code, 1,
        "negative cycle must be Refuted (exit 1)"
    );
    assert_eq!(parse_env(&out_cyc)?.verdict, Verdict::Refuted);

    // 5. BigInt 境界（i64 を超える大整数上下限）
    let big_law = r#"
law BigL using InitOrder {
  invariant required big_win(o: Order) {
    100000000000000000000 <= o.x and o.x < o.y and o.y <= 100000000000000000001
  }
  change pick_big(o: Order, nx: Z, ny: Z) {
    allow o.x = nx cost 1;
    allow o.y = ny cost 1;
  }
}
"#;
    ws.write("big.law", big_law)?;
    let out_big = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "init.atoms",
            "--law",
            "big.law",
            "--map",
            "m3.archmap",
            "--snapshot",
            "s0",
            "--change",
            "pick_big",
            "--no-cache",
        ],
    );
    assert_eq!(out_big.exit_code, 0, "stderr={}", out_big.stderr);
    let env_big = parse_env(&out_big)?;
    assert_eq!(env_big.verdict, Verdict::Established);
    assert_eq!(env_big.candidates.len(), 1);
    let big_params =
        jget(&env_big.candidates[0].payload, "param_assignments").expect("param_assignments");
    assert_eq!(
        jget(big_params, "nx").and_then(jstr),
        Some("100000000000000000000")
    );
    assert_eq!(
        jget(big_params, "ny").and_then(jstr),
        Some("100000000000000000001")
    );

    // 6. 上下限が閉じていない無限解系 => fail-closed Undetermined (exit 2)
    let unb_law = r#"
law UnbL using InitOrder {
  invariant required open_order(o: Order) {
    o.x < o.y
  }
  change pick_open(o: Order, nx: Z, ny: Z) {
    allow o.x = nx cost 1;
    allow o.y = ny cost 1;
  }
}
"#;
    ws.write("unb.law", unb_law)?;
    let out_unb = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "init.atoms",
            "--law",
            "unb.law",
            "--map",
            "m3.archmap",
            "--snapshot",
            "s0",
            "--change",
            "pick_open",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_unb.exit_code, 2,
        "unbounded Z inequality must return Undetermined (exit 2), got: {}",
        out_unb.stdout
    );
    let env_unb = parse_env(&out_unb)?;
    assert_eq!(env_unb.verdict, Verdict::Undetermined);
    Ok(())
}

/// AC7(2): SHIGURE 論文 §6.5 の 7 件編集式 (z + 3*d_C + d_G + 2*d_V == 3, d_*, z in [-1, 1])。
#[test]
fn ac7_2_paper_section_6_5_seven_edits_equation() -> TRes {
    let ws = TempWs::new("ac7_paper65")?;
    let schema = r#"
schema Ledger version 1 {
  entity Edit "edit" {
    z: Z "z";
    dc: Z "d_C";
    dg: Z "d_G";
    dv: Z "d_V";
  }
}
"#;
    let law = r#"
law Paper65 using Ledger {
  invariant required balance(e: Edit) {
    e.z + 3 * e.dc + e.dg + 2 * e.dv == 3
    and -1 <= e.z and e.z <= 1
    and -1 <= e.dc and e.dc <= 1
    and -1 <= e.dg and e.dg <= 1
    and -1 <= e.dv and e.dv <= 1
  }
  change apply_edit(e: Edit, z: Z, dc: Z, dg: Z, dv: Z) {
    allow e.z = z cost 1;
    allow e.dc = dc cost 1;
    allow e.dg = dg cost 1;
    allow e.dv = dv cost 1;
  }
}
"#;
    let map = r#"
archmap M using Ledger {
  origin spec specification via static_analysis note "paper-6.5";
  snapshot s0 by spec {
    subject e: Edit { z = 0; dc = 0; dg = 0; dv = 0; }
  }
}
"#;
    ws.write("p65.atoms", schema)?;
    ws.write("p65.law", law)?;
    ws.write("p65.archmap", map)?;

    let out = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "p65.atoms",
            "--law",
            "p65.law",
            "--map",
            "p65.archmap",
            "--snapshot",
            "s0",
            "--change",
            "apply_edit",
            "--max-candidates",
            "10",
            "--no-cache",
            "--full-evidence",
        ],
    );
    assert_eq!(out.exit_code, 0, "stderr={}", out.stderr);
    let env = parse_env(&out)?;
    assert_eq!(env.verdict, Verdict::Established);
    assert_eq!(env.candidates.len(), 7, "expected all 7 paper §6.5 edits");
    let ev = load_evidence(&ws, &env);
    let cert = jget(&ev, "certificates")
        .and_then(|c| jget(c, "bounded_int_difference"))
        .expect("bounded_int_difference certificate");
    assert_eq!(
        jget(cert, "solution_set_cardinality").and_then(jnat),
        Some(7)
    );
    assert_eq!(
        jget(cert, "all_solutions_verified").and_then(jbool),
        Some(true)
    );

    let mut found = BTreeSet::new();
    for c in &env.candidates {
        assert_eq!(
            jget(&c.payload, "reevaluation_verified").and_then(jbool),
            Some(true)
        );
        let p = jget(&c.payload, "param_assignments").unwrap();
        let tup = (
            jget(p, "dc").and_then(jstr).unwrap().to_owned(),
            jget(p, "dg").and_then(jstr).unwrap().to_owned(),
            jget(p, "dv").and_then(jstr).unwrap().to_owned(),
            jget(p, "z").and_then(jstr).unwrap().to_owned(),
        );
        found.insert(tup);
    }
    let expected: BTreeSet<(String, String, String, String)> = [
        ("0", "0", "1", "1"),
        ("0", "1", "1", "0"),
        ("1", "1", "-1", "1"),
        ("1", "-1", "0", "1"),
        ("1", "0", "0", "0"),
        ("1", "1", "0", "-1"),
        ("1", "-1", "1", "-1"),
    ]
    .into_iter()
    .map(|(a, b, c, d)| (a.to_owned(), b.to_owned(), c.to_owned(), d.to_owned()))
    .collect();
    assert_eq!(found, expected);
    Ok(())
}

/// AC8(1): Q 上の厳密不等式 (`<`/`>`) および等式+不等式混合系の RREF 前消去と Farkas/IIS 証跡。
#[test]
fn ac8_1_q_strict_inequality_and_mixed_rref_pre_elim() -> TRes {
    let ws = TempWs::new("ac8_q_strict")?;
    let schema = r#"
schema QS version 1 {
  entity Pt "pt" { x: Q "x"; y: Q "y"; z: Q "z"; }
}
"#;
    let law_ok = r#"
law QOk using QS {
  invariant required region(p: Pt) {
    p.x + p.y == 2/1 and p.z == p.x + 1/1 and p.x > 0/1 and p.y > 1/1
  }
  change move_pt(p: Pt, nx: Q, ny: Q, nz: Q) {
    allow p.x = nx cost 1;
    allow p.y = ny cost 1;
    allow p.z = nz cost 1;
  }
}
"#;
    let law_bad = r#"
law QBad using QS {
  invariant required empty_region(p: Pt) {
    p.x + p.y == 2/1 and p.x > 1/1 and p.y >= 1/1
  }
  change move_pt(p: Pt, nx: Q, ny: Q) {
    allow p.x = nx cost 1;
    allow p.y = ny cost 1;
  }
}
"#;
    let map = r#"
archmap QM using QS {
  origin o specification via static_analysis note "q-strict";
  snapshot s0 by o { subject p: Pt { x = 0/1; y = 0/1; z = 0/1; } }
}
"#;
    ws.write("q.atoms", schema)?;
    ws.write("q_ok.law", law_ok)?;
    ws.write("q_bad.law", law_bad)?;
    ws.write("q.archmap", map)?;

    let out_ok = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "q.atoms",
            "--law",
            "q_ok.law",
            "--map",
            "q.archmap",
            "--snapshot",
            "s0",
            "--change",
            "move_pt",
            "--no-cache",
        ],
    );
    assert_eq!(out_ok.exit_code, 0, "stderr={}", out_ok.stderr);
    let env_ok = parse_env(&out_ok)?;
    assert_eq!(env_ok.verdict, Verdict::Established);
    assert_eq!(
        jget(&env_ok.candidates[0].payload, "reevaluation_verified").and_then(jbool),
        Some(true)
    );

    let out_bad = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "q.atoms",
            "--law",
            "q_bad.law",
            "--map",
            "q.archmap",
            "--snapshot",
            "s0",
            "--change",
            "move_pt",
            "--no-cache",
            "--full-evidence",
        ],
    );
    assert_eq!(
        out_bad.exit_code, 1,
        "strict boundary contradiction must be Refuted (exit 1)"
    );
    let env_bad = parse_env(&out_bad)?;
    assert_eq!(env_bad.verdict, Verdict::Refuted);
    let ev_bad = load_evidence(&ws, &env_bad);
    let certs_bad = jget(&ev_bad, "certificates").expect("certificates");
    assert!(
        jget(certs_bad, "halfspace_farkas").is_some()
            || jget(certs_bad, "farkas_certificate").is_some()
            || !env_bad.findings.is_empty(),
        "expected Farkas/IIS obstruction witness: certs={certs_bad:?}, findings={:?}",
        env_bad.findings
    );
    Ok(())
}

/// AC8(2): 固定条件 `if`/`match`/`=>`/`||` の静的特化（`solve` / `--optimize` / `--future-req` の 3 モード＋未観測 fail-closed）。
#[test]
fn ac8_2_static_specialization_across_three_solve_modes() -> TRes {
    let ws = TempWs::new("ac8_spec")?;
    let schema = r#"
schema SpecS version 1 {
  data Mode "mode" { Fast "fast"; Safe "safe"; }
  entity Cfg "cfg" {
    mode: Mode "mode";
    flag: Bool "flag";
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law SpecL using SpecS {
  invariant required routed(c: Cfg) {
    (if c.flag then c.x == 2/1 else c.x == 99/1)
    and (match c.mode {
      Mode.Fast => c.x == 2/1;
      Mode.Safe => c.y == 77/1;
    })
    and (c.flag implies c.x == 2/1)
    and ((not c.flag) or c.x == 2/1)
  }
  invariant optional future_shift(c: Cfg, t: Q) {
    (if c.flag then c.x + c.y == 5/1 + t else c.x == 0/1)
  }
  change tune(c: Cfg, nx: Q, ny: Q) {
    allow c.x = if c.flag then nx else 0/1 cost 1;
    allow c.y = ny cost 1;
    fix c.mode;
    fix c.flag;
  }
}
"#;
    let map = r#"
archmap SpecM using SpecS {
  origin o specification via static_analysis note "spec";
  snapshot s0 by o {
    subject c: Cfg { mode = Mode.Fast; flag = true; x = 0/1; y = 0/1; }
  }
  snapshot s_miss by o {
    subject c: Cfg { mode = Mode.Fast; x = 0/1; y = 0/1; }
  }
}
"#;
    ws.write("s.atoms", schema)?;
    ws.write("s.law", law)?;
    ws.write("s.archmap", map)?;

    // 1. Standard solve
    let out_std = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "s.atoms",
            "--law",
            "s.law",
            "--map",
            "s.archmap",
            "--snapshot",
            "s0",
            "--change",
            "tune",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_std.exit_code, 0,
        "stderr={}, stdout={}",
        out_std.stderr, out_std.stdout
    );
    assert_eq!(parse_env(&out_std)?.verdict, Verdict::Established);

    // 2. Optimize scope
    let out_opt = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "s.atoms",
            "--law",
            "s.law",
            "--map",
            "s.archmap",
            "--snapshot",
            "s0",
            "--change",
            "tune",
            "--optimize",
            "scope",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_opt.exit_code, 0,
        "stderr={}, stdout={}",
        out_opt.stderr, out_opt.stdout
    );
    assert_eq!(parse_env(&out_opt)?.verdict, Verdict::Established);

    // 3. Future-req
    let out_fr = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "s.atoms",
            "--law",
            "s.law",
            "--map",
            "s.archmap",
            "--snapshot",
            "s0",
            "--change",
            "tune",
            "--future-req",
            "SpecL.future_shift",
            "--req-dir",
            "t=1",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_fr.exit_code, 0,
        "stderr={}, stdout={}",
        out_fr.stderr, out_fr.stdout
    );
    assert_eq!(parse_env(&out_fr)?.verdict, Verdict::Established);

    // 4. Unobserved fixed condition => fail-closed Undetermined with missing_slots
    let out_miss = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "s.atoms",
            "--law",
            "s.law",
            "--map",
            "s.archmap",
            "--snapshot",
            "s_miss",
            "--change",
            "tune",
            "--no-cache",
        ],
    );
    assert_eq!(out_miss.exit_code, 2, "unobserved condition must be exit 2");
    let env_miss = parse_env(&out_miss)?;
    assert_eq!(env_miss.verdict, Verdict::Undetermined);
    assert!(!env_miss.missing_slots.is_empty());
    Ok(())
}

/// AC8(3): `Q`/`Fp` の `!=` 自動低下（`invertible`）とアフィン `Q`+`invertible` 高速経路（`Z` の `!=` は fail-closed 維持）。
#[test]
fn ac8_3_field_neq_invertible_and_z_neq_fail_closed() -> TRes {
    let ws = TempWs::new("ac8_neq")?;
    let schema = r#"
schema NeqS version 1 {
  entity QBox "qb" { x: Q "x"; y: Q "y"; }
  entity FpBox "fb" { a: Fp(5) "a"; b: Fp(5) "b"; }
  entity ZBox "zb" { k: Z "k"; }
}
"#;
    let law_q_ok = r#"
law QNeqOk using NeqS {
  invariant required nonzero_pair(q: QBox) {
    q.x + q.y == 1/1 and q.x != 0/1 and q.y != 0/1
  }
  change set_q(q: QBox, nx: Q, ny: Q) {
    allow q.x = nx cost 1;
    allow q.y = ny cost 1;
  }
}
"#;
    let law_q_refuted = r#"
law QNeqBad using NeqS {
  invariant required impossible_unique(q: QBox) {
    q.x == 1/1 and q.y == 2/1 and q.x != 1/1
  }
  change set_q(q: QBox, nx: Q, ny: Q) {
    allow q.x = nx cost 1;
    allow q.y = ny cost 1;
  }
}
"#;
    let law_fp_ok = r#"
law FpNeqOk using NeqS {
  invariant required nonzero_fp(f: FpBox) {
    f.a + f.b == 1 mod 5 and f.a != 0 mod 5
  }
  change set_fp(f: FpBox, na: Fp(5), nb: Fp(5)) {
    allow f.a = na cost 1;
    allow f.b = nb cost 1;
  }
}
"#;
    let law_z_fc = r#"
law ZNeqFc using NeqS {
  invariant required nonzero_z(z: ZBox) {
    z.k != 0
  }
  change set_z(z: ZBox, nk: Z) {
    allow z.k = nk cost 1;
  }
}
"#;
    let map = r#"
archmap NeqM using NeqS {
  origin o specification via static_analysis note "neq";
  snapshot s0 by o {
    subject q: QBox { x = 0/1; y = 0/1; }
    subject f: FpBox { a = 0 mod 5; b = 0 mod 5; }
    subject z: ZBox { k = 0; }
  }
}
"#;
    ws.write("n.atoms", schema)?;
    ws.write("q_ok.law", law_q_ok)?;
    ws.write("q_bad.law", law_q_refuted)?;
    ws.write("fp_ok.law", law_fp_ok)?;
    ws.write("z_fc.law", law_z_fc)?;
    ws.write("n.archmap", map)?;

    // 1. Q affine + != => Established
    let out_q = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "n.atoms",
            "--law",
            "q_ok.law",
            "--map",
            "n.archmap",
            "--snapshot",
            "s0",
            "--change",
            "set_q",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_q.exit_code, 0,
        "stderr={}, stdout={}",
        out_q.stderr, out_q.stdout
    );
    let env_q = parse_env(&out_q)?;
    assert_eq!(env_q.verdict, Verdict::Established);
    assert_eq!(
        jget(&env_q.candidates[0].payload, "reevaluation_verified").and_then(jbool),
        Some(true)
    );

    // 2. Q unique point violating != (kernel_basis.is_empty() bug regression) => Refuted
    let out_qbad = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "n.atoms",
            "--law",
            "q_bad.law",
            "--map",
            "n.archmap",
            "--snapshot",
            "s0",
            "--change",
            "set_q",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_qbad.exit_code, 1,
        "unique point violating != must be Refuted"
    );
    assert_eq!(parse_env(&out_qbad)?.verdict, Verdict::Refuted);

    // 3. Fp != => Established
    let out_fp = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "n.atoms",
            "--law",
            "fp_ok.law",
            "--map",
            "n.archmap",
            "--snapshot",
            "s0",
            "--change",
            "set_fp",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_fp.exit_code, 0,
        "stderr={}, stdout={}",
        out_fp.stderr, out_fp.stdout
    );
    assert_eq!(parse_env(&out_fp)?.verdict, Verdict::Established);

    // 4. Z != => fail-closed Undetermined (exit 2)
    let out_z = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "n.atoms",
            "--law",
            "z_fc.law",
            "--map",
            "n.archmap",
            "--snapshot",
            "s0",
            "--change",
            "set_z",
            "--no-cache",
        ],
    );
    assert_eq!(out_z.exit_code, 2, "Z != must stay fail-closed (exit 2)");
    assert_eq!(parse_env(&out_z)?.verdict, Verdict::Undetermined);
    Ok(())
}

/// AC8(4): `solve --diagnose` の 4 音源の輪（定理 9.8: 共有線形形式・dim N・ずれ）＋ `--rational-relax` の最小素数法 2。
#[test]
fn ac8_4_four_source_ring_syzygy_and_rational_relax_min_prime() -> TRes {
    let ws = TempWs::new("ac8_syzygy")?;
    let schema = r#"
schema RingS version 1 {
  entity Sound "sound" { x0: Q "x0"; x1: Q "x1"; x2: Q "x2"; x3: Q "x3"; }
  entity Parity "parity" { k: Z "k"; }
}
"#;
    let law_ring = r#"
law RingL using RingS {
  invariant required edge01(s: Sound) { s.x0 - s.x1 == 1/1 }
  invariant required edge12(s: Sound) { s.x1 - s.x2 == 1/1 }
  invariant required edge23(s: Sound) { s.x2 - s.x3 == 1/1 }
  invariant required edge30(s: Sound) { s.x3 - s.x0 == 1/1 }
  change tune(s: Sound, a: Q, b: Q, c: Q, d: Q) {
    allow s.x0 = a cost 1;
    allow s.x1 = b cost 1;
    allow s.x2 = c cost 1;
    allow s.x3 = d cost 1;
  }
}
"#;
    let law_parity = r#"
law ParityL using RingS {
  invariant required odd_twice(p: Parity) { 2 * p.k == 1 }
  change pick_k(p: Parity, nk: Z) {
    allow p.k = nk cost 1;
  }
}
"#;
    let map = r#"
archmap RingM using RingS {
  origin o specification via static_analysis note "ring";
  snapshot s0 by o {
    subject s: Sound { x0 = 0/1; x1 = 0/1; x2 = 0/1; x3 = 0/1; }
    subject p: Parity { k = 0; }
  }
}
"#;
    ws.write("r.atoms", schema)?;
    ws.write("ring.law", law_ring)?;
    ws.write("parity.law", law_parity)?;
    ws.write("r.archmap", map)?;

    // 1. 4-source ring --diagnose => Refuted + linear_syzygy_agreement (dim_n == 1, dim_n2 == 0, pairwise_sufficient == false)
    let out_ring = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "r.atoms",
            "--law",
            "ring.law",
            "--map",
            "r.archmap",
            "--snapshot",
            "s0",
            "--change",
            "tune",
            "--diagnose",
            "--no-cache",
            "--full-evidence",
        ],
    );
    assert_eq!(
        out_ring.exit_code, 1,
        "inconsistent ring must be Refuted, stdout={}",
        out_ring.stdout
    );
    let env_ring = parse_env(&out_ring)?;
    assert_eq!(env_ring.verdict, Verdict::Refuted);
    let ev_ring = load_evidence(&ws, &env_ring);
    let syz = jget(&ev_ring, "certificates")
        .and_then(|c| jget(c, "linear_syzygy_agreement"))
        .expect("linear_syzygy_agreement certificate");
    assert_eq!(jget(syz, "dim_n").and_then(jnat), Some(1));
    assert_eq!(jget(syz, "dim_n2").and_then(jnat), Some(0));
    assert_eq!(
        jget(syz, "pairwise_sufficient").and_then(jbool),
        Some(false)
    );
    let basis = match jget(syz, "shared_linear_forms") {
        Some(WireJson::Arr(a)) => a,
        other => panic!("expected shared_linear_forms array, got {other:?}"),
    };
    assert_eq!(basis.len(), 1);
    assert_eq!(
        jget(&basis[0], "mismatch_zero").and_then(jbool),
        Some(false)
    );
    assert_eq!(jget(&basis[0], "is_pairwise").and_then(jbool), Some(false));
    assert_eq!(
        jget(syz, "has_nonzero_mismatch").and_then(jbool),
        Some(true)
    );

    // 2. --rational-relax on 2*k == 1 => Refuted + minimal_prime_modulus == "2"
    let out_par = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "r.atoms",
            "--law",
            "parity.law",
            "--map",
            "r.archmap",
            "--snapshot",
            "s0",
            "--change",
            "pick_k",
            "--rational-relax",
            "--no-cache",
            "--full-evidence",
        ],
    );
    assert_eq!(
        out_par.exit_code, 1,
        "2*k == 1 over Z must be Refuted, stdout={}",
        out_par.stdout
    );
    let env_par = parse_env(&out_par)?;
    assert_eq!(env_par.verdict, Verdict::Refuted);
    let ev_par = load_evidence(&ws, &env_par);
    let rr = jget(&ev_par, "certificates")
        .and_then(|c| jget(c, "rational_relaxation"))
        .expect("rational_relaxation certificate");
    assert_eq!(
        jget(rr, "minimal_prime_modulus").and_then(jnat),
        Some(2),
        "expected minimal_prime_modulus=2, got {rr:?}"
    );
    Ok(())
}

/// AC8(5): `triage` の有限 enum (`data`) 競合候補対応 ＋ `verify` / `solve` の `--law-module <MOD>` 絞り込み。
#[test]
fn ac8_5_triage_finite_enum_and_law_module_scoping() -> TRes {
    let ws = TempWs::new("ac8_triage_mod")?;
    let schema = r#"
schema ModS version 1 {
  data Tier "tier" { Low "low"; Mid "mid"; High "high"; }
  entity Svc "svc" {
    tier: Tier "tier";
    x: Z "x";
  }
}
"#;
    let law_a = r#"
law BeforeLaw using ModS {
  invariant required need_high(s: Svc) { s.tier == Tier.High }
  invariant required x_one(s: Svc) { s.x == 1 }
  operation bump(s: Svc) { s.x' = s.x; }
  change fix_x(s: Svc, nx: Z) {
    allow s.x = nx cost 1;
  }
}
"#;
    let law_b = r#"
law AfterLaw using ModS {
  invariant required x_two(s: Svc) { s.x == 2 }
  operation keep(s: Svc) { s.x' = s.x; }
  change fix_x(s: Svc, nx: Z) {
    allow s.x = nx cost 1;
  }
}
"#;
    let law_empty = r#"
law EmptyLaw using ModS {
  view peek_x(s: Svc): Z = s.x;
  change noop_x(s: Svc, nx: Z) {
    allow s.x = nx cost 1;
    goal s.x' == 5;
  }
}
"#;
    let map_triage = r#"
archmap TriageM using ModS {
  origin o_static observed via static_analysis @ "svc.rs:1-5";
  snapshot s0 by o_static {
    subject s: Svc { tier = Tier.Low; x = 1; }
  }
}
"#;
    let map_mod = r#"
archmap ModM using ModS {
  origin o specification via static_analysis note "mod";
  snapshot s0 by o {
    subject s: Svc { tier = Tier.High; x = 2; }
  }
}
"#;
    ws.write("m.atoms", schema)?;
    ws.write("before.law", law_a)?;
    ws.write("after.law", law_b)?;
    ws.write("empty.law", law_empty)?;
    ws.write("mod.archmap", map_mod)?;
    let ws_tr = TempWs::new("ac8_triage_enum")?;
    ws_tr.write(
        "svc.rs",
        "fn a() {}\nfn b() {}\nfn c() {}\nfn d() {}\nfn e() {}\n",
    )?;
    ws_tr.setup_ws(schema, law_a, map_triage)?;

    let rec_c = cli(
        &ws_tr,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "s0",
            "--candidate",
            "--origin",
            "o_llm",
            "--mode",
            "proposed",
            "--via",
            "llm_candidate",
            "--note",
            "llm enum reading",
            "--set",
            "s.tier=Tier.High",
        ],
    );
    assert_eq!(rec_c.exit_code, 0, "rec_c={}", rec_c.stdout);

    // 1. triage on finite nullary enum candidate conflict (Low vs High) => NOT undetermined!
    let out_tr = cli(
        &ws_tr,
        &[
            "triage",
            "--snapshot",
            "s0",
            "--no-cache",
            "--full-evidence",
        ],
    );
    assert_ne!(
        out_tr.exit_code, 2,
        "triage on finite nullary enum must NOT fall back to undetermined, stderr={}, stdout={}",
        out_tr.stderr, out_tr.stdout
    );
    let env_tr = parse_env(&out_tr)?;
    assert_eq!(env_tr.verdict, Verdict::Refuted);
    assert!(!env_tr.findings.is_empty());
    let ev_tr = load_evidence(&ws_tr, &env_tr);
    assert!(
        jget(&ev_tr, "certificates")
            .and_then(|c| jget(c, "enum_codecs"))
            .is_some(),
        "expected enum_codecs certificate in triage evidence: {ev_tr:?}"
    );

    // 2. verify --law-module AfterLaw (x == 2 holds) vs BeforeLaw (x == 1 fails)
    let out_va = cli(
        &ws,
        &[
            "verify",
            "--schema",
            "m.atoms",
            "--law",
            "before.law",
            "--law",
            "after.law",
            "--law",
            "empty.law",
            "--map",
            "mod.archmap",
            "--snapshot",
            "s0",
            "--law-module",
            "AfterLaw",
            "--no-cache",
        ],
    );
    assert_eq!(out_va.exit_code, 0, "AfterLaw must pass: {}", out_va.stdout);
    assert_eq!(parse_env(&out_va)?.verdict, Verdict::Established);

    let out_vb = cli(
        &ws,
        &[
            "verify",
            "--schema",
            "m.atoms",
            "--law",
            "before.law",
            "--law",
            "after.law",
            "--map",
            "mod.archmap",
            "--snapshot",
            "s0",
            "--law-module",
            "BeforeLaw",
            "--no-cache",
        ],
    );
    assert_eq!(out_vb.exit_code, 1, "BeforeLaw must be Refuted (x=2 != 1)");
    assert_eq!(parse_env(&out_vb)?.verdict, Verdict::Refuted);

    // 3. verify --law-module EmptyLaw (0 invariants in module must NOT pull in BeforeLaw)
    let out_ve = cli(
        &ws,
        &[
            "verify",
            "--schema",
            "m.atoms",
            "--law",
            "before.law",
            "--law",
            "empty.law",
            "--map",
            "mod.archmap",
            "--snapshot",
            "s0",
            "--law-module",
            "EmptyLaw",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_ve.exit_code, 0,
        "EmptyLaw with 0 invariants must not evaluate BeforeLaw: {}",
        out_ve.stdout
    );

    // 4. verify --all-words --law-module AfterLaw
    let out_vw = cli(
        &ws,
        &[
            "verify",
            "--schema",
            "m.atoms",
            "--law",
            "before.law",
            "--law",
            "after.law",
            "--map",
            "mod.archmap",
            "--snapshot",
            "s0",
            "--all-words",
            "--law-module",
            "AfterLaw",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_vw.exit_code, 0,
        "stderr={}, stdout={}",
        out_vw.stderr, out_vw.stdout
    );
    assert_eq!(parse_env(&out_vw)?.verdict, Verdict::Established);

    // 5. solve --law-module disambiguates short --change fix_x and scopes invariants
    let out_sb = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "m.atoms",
            "--law",
            "before.law",
            "--law",
            "after.law",
            "--map",
            "mod.archmap",
            "--snapshot",
            "s0",
            "--law-module",
            "BeforeLaw",
            "--change",
            "fix_x",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_sb.exit_code, 0,
        "stderr={}, stdout={}",
        out_sb.stderr, out_sb.stdout
    );
    let env_sb = parse_env(&out_sb)?;
    assert_eq!(env_sb.verdict, Verdict::Established);
    assert_eq!(
        jget(&env_sb.candidates[0].payload, "param_assignments")
            .and_then(|p| jget(p, "nx"))
            .and_then(jstr),
        Some("1")
    );

    // 6. solve --law-module EmptyLaw (0 invariants -> goal x' == 5 must NOT fail BeforeLaw.x_one)
    let out_se = cli(
        &ws,
        &[
            "solve",
            "--schema",
            "m.atoms",
            "--law",
            "before.law",
            "--law",
            "empty.law",
            "--map",
            "mod.archmap",
            "--snapshot",
            "s0",
            "--law-module",
            "EmptyLaw",
            "--change",
            "noop_x",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_se.exit_code, 0,
        "stderr={}, stdout={}",
        out_se.stderr, out_se.stdout
    );
    assert_eq!(parse_env(&out_se)?.verdict, Verdict::Established);

    // 7. Unknown --law-module => usage error (exit 64)
    let out_unk = cli(
        &ws,
        &[
            "verify",
            "--schema",
            "m.atoms",
            "--law",
            "before.law",
            "--map",
            "mod.archmap",
            "--snapshot",
            "s0",
            "--law-module",
            "NoSuchMod",
            "--no-cache",
        ],
    );
    assert_eq!(out_unk.exit_code, 64, "unknown --law-module must exit 64");

    // 8. Cross-module --target with --law-module => usage error (exit 64)
    let out_cross = cli(
        &ws,
        &[
            "verify",
            "--schema",
            "m.atoms",
            "--law",
            "before.law",
            "--law",
            "after.law",
            "--map",
            "mod.archmap",
            "--snapshot",
            "s0",
            "--law-module",
            "AfterLaw",
            "--target",
            "BeforeLaw.x_one",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_cross.exit_code, 64,
        "cross-module --target must exit 64, got {}",
        out_cross.exit_code
    );
    Ok(())
}
