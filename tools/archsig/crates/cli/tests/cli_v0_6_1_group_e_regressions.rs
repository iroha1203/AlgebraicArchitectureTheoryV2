//! ArchSig v0.6.1 Group E（AC11）CLI 統合・回帰・反例テスト。
//!
//! - AC11(1): 操作グラフによる有限決定（定理 23.1）— 分離不足（j 非全射）と延長障害（j 非単射・3頂点道 0-1-2 反例）、
//!   完全決定、およびガード付き操作の fail-closed（`guarded_operation_requires_model_check`）。
//! - AC11(2): 局所観測表からの大域モデル・全射復元（定理 22.2 / 22.5・`compose --assemble`）および
//!   有限行列修復の再同定 groupoid（`C_S^0`・`ker d^0`・不能時 `\psi`、定理 23.2）と有限担体修復（全解・比較射・不能反証）。
//! - AC11(3): `plan-obs --from-trace` 最小実現ハンドル → 4 コマンド直結（`verify --on --all-words` / `solve --on` /
//!   `tla export --on` / `plan-obs --test-cases --on`）、および語長不足（< 2N-1）・未検証ハンドルの fail-closed。
//! - AC11(4): `record --on <handle>#<idx>`（`solve` / `plan-obs --from-trace` / `compose --assemble`）の `proposed`
//!   原子的実体化・`observed` 非汚染（`--mode observed` / 既存 `observed` 由来・スナップショット拒否）、および
//!   `verify --all-words` の定理 24.3 所属恒等式証明（`uniform_word_length_membership`）。

use crate::common::{TRes, TempWs};
use archsig_ir::{EvidenceDoc, IrResult, Verdict, WireJsonExt};

fn cli(ws: &TempWs, args: &[&str]) -> (i32, String, String) {
    let out = crate::common::cli(ws, args);
    (i32::from(out.exit_code), out.stdout, out.stderr)
}

fn parse_env(stdout: &str) -> TRes<archsig_ir::ResponseEnvelope> {
    let line = stdout.trim_end_matches('\n');
    Ok(archsig_ir::ResponseEnvelope::from_json_bytes(
        line.as_bytes(),
    )?)
}

fn load_evidence(ws: &TempWs, handle: &str) -> IrResult<EvidenceDoc> {
    archsig_ir::store::load_evidence(&ws.root.join(".archsig"), handle)
}

fn require_handle(env: &archsig_ir::ResponseEnvelope) -> String {
    env.handle
        .clone()
        .expect("expected persistent handle on compute response")
}

// =========================================================================
// AC11(1): 定理 23.1 操作グラフ有限決定（分離不足 vs 延長障害・3頂点道反例・ガード fail-closed）
// =========================================================================

#[test]
fn group_e_ac11_1_op_graph_three_vertex_path_separates_but_fails_extension() -> TRes {
    let ws = TempWs::new("e_op_graph_path3")?;
    let schema = r#"
schema Path3 version 1 {
  entity V0 "vertex 0" { flag: Bool "internal bit"; }
  entity V1 "vertex 1" { flag: Bool "internal bit"; }
  entity V2 "vertex 2" { flag: Bool "internal bit"; }
}
"#;
    // 3 頂点道 V0 --(e01)--> V1 --(e12)--> V2 に対し、F = {V0, V2} のみ expose（中点 V1 未観測）
    let law = r#"
law LPath3 using Path3 {
  operation e01(a: V0, b: V1) {
    a.flag' = a.flag;
    b.flag' = b.flag;
  }
  operation e12(b: V1, c: V2) {
    b.flag' = b.flag;
    c.flag' = c.flag;
  }
  expose obs_v0(a: V0) { reads a.flag; }
  expose obs_v2(c: V2) { reads c.flag; }
}
"#;
    let map = r#"
archmap MPath3 using Path3 {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject n0: V0 { flag = true; }
    subject n1: V1 { flag = missing; }
    subject n2: V2 { flag = false; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    let (code, stdout, stderr) = cli(&ws, &["plan-obs", "--op-graph", "--snapshot", "s0"]);
    assert_eq!(
        code, 1,
        "expected Refuted (exit 1), stderr={stderr}, stdout={stdout}"
    );
    let env = parse_env(&stdout)?;
    assert_eq!(env.verdict, Verdict::Refuted);

    let ev = load_evidence(&ws, &require_handle(&env))?;
    let cert = ev
        .certificates
        .get("op_graph_determination")
        .expect("missing op_graph_determination certificate");
    let obj = cert.as_obj("op_graph_determination")?;
    assert!(obj["separation_holds"].as_bool("sep")?);
    assert!(!(obj["extension_holds"].as_bool("ext")?));
    assert!(!(obj["finitely_determined"].as_bool("det")?));
    assert!(obj["remediation_verified"].as_bool("rem")?);
    let bridges = obj["min_bridge_vertices"].as_arr("bridges")?;
    assert_eq!(bridges.len(), 1);
    assert_eq!(bridges[0].as_str("bridge0")?, "n1");

    // Finding は延長障害のみで、分離不足と厳密に分離されていること
    assert!(
        env.findings
            .iter()
            .any(|f| f.code.as_str() == "op_graph_extension_obstruction")
    );
    assert!(
        !env.findings
            .iter()
            .any(|f| f.code.as_str() == "op_graph_separation_deficit")
    );
    assert!(
        !env.next_actions.is_empty(),
        "expected next_actions pointing to bridge vertex n1"
    );
    Ok(())
}

#[test]
fn group_e_ac11_1_op_graph_separation_deficit_and_full_determination_and_guarded_fail_closed()
-> TRes {
    // 1. 非連結 2 成分（V0 と V1 に辺なし、V0 のみ観測）-> 分離不足（j 非全射）、延長は成立
    let ws1 = TempWs::new("e_op_graph_sep")?;
    let schema = r#"
schema TwoComp version 1 {
  entity A "comp A" { b: Bool "bit"; }
  entity B "comp B" { b: Bool "bit"; }
}
"#;
    let law_sep = r#"
law LSep using TwoComp {
  operation tick_a(a: A) { a.b' = a.b; }
  operation tick_b(b: B) { b.b' = b.b; }
  expose obs_a(a: A) { reads a.b; }
}
"#;
    let map_sep = r#"
archmap MSep using TwoComp {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject sa: A { b = true; }
    subject sb: B { b = false; }
  }
}
"#;
    ws1.setup_ws(schema, law_sep, map_sep)?;
    let (code, stdout, stderr) = cli(&ws1, &["plan-obs", "--op-graph", "--snapshot", "s0"]);
    assert_eq!(code, 1, "stderr={stderr}, stdout={stdout}");
    let env = parse_env(&stdout)?;
    assert_eq!(env.verdict, Verdict::Refuted);
    let ev = load_evidence(&ws1, &require_handle(&env))?;
    let obj = ev.certificates["op_graph_determination"].as_obj("op_graph")?;
    assert!(!(obj["separation_holds"].as_bool("sep")?));
    assert!(obj["extension_holds"].as_bool("ext")?);
    assert!(
        env.findings
            .iter()
            .any(|f| f.code.as_str() == "op_graph_separation_deficit")
    );
    assert!(
        !env.findings
            .iter()
            .any(|f| f.code.as_str() == "op_graph_extension_obstruction")
    );

    // 2. 全成分観測済み -> Established（finitely_determined == true）
    let ws2 = TempWs::new("e_op_graph_ok")?;
    let law_ok = r#"
law LOk using TwoComp {
  operation link(a: A, b: B) {
    a.b' = a.b;
    b.b' = b.b;
  }
  expose obs_a(a: A) { reads a.b; }
  expose obs_b(b: B) { reads b.b; }
}
"#;
    ws2.setup_ws(schema, law_ok, map_sep)?;
    let (code2, stdout2, stderr2) = cli(&ws2, &["plan-obs", "--op-graph", "--snapshot", "s0"]);
    assert_eq!(code2, 0, "stderr={stderr2}, stdout={stdout2}");
    let env2 = parse_env(&stdout2)?;
    assert_eq!(env2.verdict, Verdict::Established);
    let ev2 = load_evidence(&ws2, &require_handle(&env2))?;
    assert!(
        ev2.certificates["op_graph_determination"].as_obj("ok")?["finitely_determined"]
            .as_bool("det")?
    );

    // 3. ガード付き操作（when ガード）-> fail-closed Undetermined (exit 2)
    let ws3 = TempWs::new("e_op_graph_guarded")?;
    let law_guarded = r#"
law LGuarded using TwoComp {
  operation guarded_link(a: A, b: B) when a.b == true {
    a.b' = a.b;
    b.b' = b.b;
  }
  expose obs_a(a: A) { reads a.b; }
}
"#;
    ws3.setup_ws(schema, law_guarded, map_sep)?;
    let (code3, stdout3, stderr3) = cli(&ws3, &["plan-obs", "--op-graph", "--snapshot", "s0"]);
    assert_eq!(
        code3, 2,
        "expected exit 2 Undetermined, stderr={stderr3}, stdout={stdout3}"
    );
    let env3 = parse_env(&stdout3)?;
    assert_eq!(env3.verdict, Verdict::Undetermined);
    assert!(
        env3.findings
            .iter()
            .any(|f| f.code.as_str() == "guarded_operation_requires_model_check")
    );
    Ok(())
}

// =========================================================================
// AC11(2): 定理 22.2/22.5 局所表復元（compose --assemble）＋ 定理 23.2 再同定 groupoid（solve）
// =========================================================================

#[test]
fn group_e_ac11_2_compose_assemble_local_table_and_op_graph_certs() -> TRes {
    // 有限担体（Bool / enum）2 スナップショット統合 -> local_table_reconstruction + op_graph_determination
    let ws = TempWs::new("e_assemble_finite")?;
    let schema = r#"
schema FinAsm version 1 {
  data Role "node role" {
    Primary "primary";
    Replica "replica";
  }
  entity Node "cluster node" {
    role: Role "role";
    healthy: Bool "health";
  }
}
"#;
    let law = r#"
law LFinAsm using FinAsm {
  correspondence same_node(a: Node -> b: Node) {
    map a.role -> b.role;
  }
  invariant required healthy_primary(n: Node) {
    n.role == Primary implies n.healthy == true
  }
}
"#;
    let map = r#"
archmap MFinAsm using FinAsm {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s_a by o1 {
    subject n_a: Node { role = Primary; healthy = true; }
  }
  snapshot s_b by o1 {
    subject n_b: Node { role = Primary; healthy = true; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    ws.write("src/lib.rs", "pub fn stub() {}\n")?;
    let (code, stdout, stderr) = cli(
        &ws,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "same_node",
            "--snapshots",
            "s_a,s_b",
        ],
    );
    assert_eq!(code, 0, "stderr={stderr}, stdout={stdout}");
    let env = parse_env(&stdout)?;
    assert_eq!(env.verdict, Verdict::Established);
    let h_asm = require_handle(&env);
    let ev = load_evidence(&ws, &h_asm)?;
    assert!(ev.certificates.contains_key("op_graph_determination"));
    let ltr = ev
        .certificates
        .get("local_table_reconstruction")
        .expect("missing local_table_reconstruction")
        .as_obj("ltr")?;
    assert!(ltr["applicable"].as_bool("app")?);
    assert!(ltr["consistent"].as_bool("cons")?);
    let morphs = ltr["endomorphisms_and_automorphisms"].as_obj("morphs")?;
    assert!(morphs["all_morphism_count"].as_u64("mc")? >= 1);
    assert!(morphs["verified"].as_bool("mv")?);

    // AC11(4) 同時に compose --assemble ハンドルから proposed スナップショットを実体化できることを検証
    let (rc, rout, rerr) = cli(
        &ws,
        &[
            "record",
            "--on",
            &format!("{h_asm}#0"),
            "--snapshot",
            "s_assembled_prop",
            "--origin",
            "orig_asm_prop",
        ],
    );
    assert_eq!(
        rc, 0,
        "record --on compose handle failed: stderr={rerr}, stdout={rout}"
    );
    let (vc, vout, verr) = cli(&ws, &["verify", "--snapshot", "s_assembled_prop"]);
    assert_eq!(
        vc, 0,
        "verify proposed assembled snap failed: stderr={verr}, stdout={vout}"
    );
    assert_eq!(parse_env(&vout)?.verdict, Verdict::Established);

    // 無限担体（Z）スナップショットの compose --assemble -> local_table_reconstruction は正直に applicable=false
    let ws_inf = TempWs::new("e_assemble_infinite")?;
    let schema_inf = r#"
schema InfAsm version 1 {
  entity Counter "counter" {
    key: Z "shared key";
    val: Z "count";
  }
}
"#;
    let law_inf = r#"
law LInfAsm using InfAsm {
  correspondence same_c(a: Counter -> b: Counter) {
    map a.key -> b.key;
  }
  invariant required nonneg_key(c: Counter) {
    c.key >= 0
  }
}
"#;
    let map_inf = r#"
archmap MInfAsm using InfAsm {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s1 by o1 { subject c1: Counter { key = 1; val = 10; } }
  snapshot s2 by o1 { subject c2: Counter { key = 1; val = 10; } }
}
"#;
    ws_inf.setup_ws(schema_inf, law_inf, map_inf)?;
    let (ci, outi, erri) = cli(
        &ws_inf,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "same_c",
            "--snapshots",
            "s1,s2",
        ],
    );
    assert_eq!(ci, 0, "stderr={erri}, stdout={outi}");
    let evi = load_evidence(&ws_inf, &require_handle(&parse_env(&outi)?))?;
    let ltr_i = evi.certificates["local_table_reconstruction"].as_obj("ltr_inf")?;
    assert!(!(ltr_i["applicable"].as_bool("app")?));
    assert_eq!(
        ltr_i["reason_code"].as_str("rc")?,
        "infinite_carrier_out_of_scope"
    );
    Ok(())
}

#[test]
fn group_e_ac11_2_solve_reidentification_groupoid_q_and_fp_and_finite_carrier() -> TRes {
    // 1. Q アフィン修復（可解・自由変数あり: x - y == 0 -> ker D_S = span{(1,1)}, gauge = span{(1,1)}）
    let ws = TempWs::new("e_groupoid_q")?;
    let schema = r#"
schema GroupoidQ version 1 {
  entity Pair "coupled pair" {
    x: Q "left";
    y: Q "right";
  }
}
"#;
    let law = r#"
law LGQ using GroupoidQ {
  invariant required eq_xy(p: Pair) {
    p.x == p.y
  }
  invariant required sum_zero(p: Pair) {
    p.x + p.y == 10/1
  }
  change free_shift(p: Pair, dx: Q, dy: Q) {
    allow p.x = dx cost 1;
    allow p.y = dy cost 1;
  }
  change impossible_fix(p: Pair, dx: Q) {
    allow p.x = dx cost 1;
  }
}
"#;
    let map = r#"
archmap MGQ using GroupoidQ {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject p1: Pair { x = 1/1; y = 3/1; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 1a. 可解（eq_xy のみ対象 -> ker D_S = 1, gauge shift (1,1) が ker D_S と一致し essential quotient = 0）
    let (c1, out1, err1) = cli(
        &ws,
        &["solve", "--change", "free_shift", "--target", "eq_xy"],
    );
    assert_eq!(c1, 0, "stderr={err1}, stdout={out1}");
    let env1 = parse_env(&out1)?;
    assert_eq!(env1.verdict, Verdict::Established);
    let ev1 = load_evidence(&ws, &require_handle(&env1))?;
    let grp1 = ev1
        .certificates
        .get("reidentification_groupoid")
        .expect("missing reidentification_groupoid on consistent Q affine repair")
        .as_obj("grp1")?;
    assert!(grp1["solvable"].as_bool("solvable")?);
    assert!(grp1["verified"].as_bool("verified")?);
    assert_eq!(grp1["solution_dim"].as_u64("kds")?, 1);
    assert_eq!(grp1["gauge_orbit_dim"].as_u64("orb")?, 1);
    assert_eq!(grp1["essential_quotient_dim"].as_u64("ess")?, 0);

    // 1b. 不能（p.y = 3/1 固定下で p.x == 3/1 かつ p.x + 3/1 == 10/1 -> 不能証人 psi != 0）
    let (c2, out2, err2) = cli(&ws, &["solve", "--change", "impossible_fix"]);
    assert_eq!(
        c2, 1,
        "expected Refuted (exit 1), stderr={err2}, stdout={out2}"
    );
    let env2 = parse_env(&out2)?;
    assert_eq!(env2.verdict, Verdict::Refuted);
    let ev2 = load_evidence(&ws, &require_handle(&env2))?;
    let grp2 = ev2
        .certificates
        .get("reidentification_groupoid")
        .expect("missing reidentification_groupoid on infeasible Q affine repair")
        .as_obj("grp2")?;
    assert!(!(grp2["solvable"].as_bool("solvable")?));
    assert!(grp2["verified"].as_bool("verified")?);
    assert!(!grp2["impossibility_witness_psi"].as_arr("psi")?.is_empty());

    // 2. Fp(5) アフィン修復 -> reidentification_groupoid 出力
    let ws_fp = TempWs::new("e_groupoid_fp")?;
    let schema_fp = r#"
schema GroupoidFp version 1 {
  entity Reg "mod-5 pair" {
    a: Fp(5) "a";
    b: Fp(5) "b";
  }
}
"#;
    let law_fp = r#"
law LGFp using GroupoidFp {
  invariant required bal(r: Reg) {
    r.a + r.b == 0 mod 5
  }
  change fix_fp(r: Reg, na: Fp(5), nb: Fp(5)) {
    allow r.a = na cost 1;
    allow r.b = nb cost 1;
  }
}
"#;
    let map_fp = r#"
archmap MGFp using GroupoidFp {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 { subject r1: Reg { a = 1 mod 5; b = 2 mod 5; } }
}
"#;
    ws_fp.setup_ws(schema_fp, law_fp, map_fp)?;
    let (cf, outf, errf) = cli(&ws_fp, &["solve", "--change", "fix_fp"]);
    assert_eq!(cf, 0, "stderr={errf}, stdout={outf}");
    let evf = load_evidence(&ws_fp, &require_handle(&parse_env(&outf)?))?;
    let grpf = evf
        .certificates
        .get("reidentification_groupoid")
        .expect("missing reidentification_groupoid on Fp(5)")
        .as_obj("grpf")?;
    assert!(grpf["solvable"].as_bool("solvable")?);
    assert!(grpf["verified"].as_bool("verified")?);

    // 3. 有限担体修復（Bool）-> finite_carrier_reconstruction 出力（可解・不能の両方）
    let ws_fin = TempWs::new("e_finite_recon")?;
    let schema_fin = r#"
schema FinRep version 1 {
  entity Switch "flag" {
    a: Bool "a";
    b: Bool "b";
  }
}
"#;
    let law_fin = r#"
law LFinRep using FinRep {
  invariant required agree(s: Switch) { s.a == s.b }
  change flip_both(s: Switch, na: Bool, nb: Bool) {
    allow s.a = na cost 1;
    allow s.b = nb cost 1;
  }
  change flip_none(s: Switch) {
    allow s.a = true cost 1;
  }
}
"#;
    let map_fin = r#"
archmap MFinRep using FinRep {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 { subject sw: Switch { a = true; b = false; } }
}
"#;
    ws_fin.setup_ws(schema_fin, law_fin, map_fin)?;
    let (cfin1, ofin1, efin1) = cli(&ws_fin, &["solve", "--change", "flip_both"]);
    assert_eq!(cfin1, 0, "stderr={efin1}, stdout={ofin1}");
    let ev_fin1 = load_evidence(&ws_fin, &require_handle(&parse_env(&ofin1)?))?;
    let fcr1 = ev_fin1
        .certificates
        .get("finite_carrier_reconstruction")
        .expect("missing finite_carrier_reconstruction")
        .as_obj("fcr1")?;
    assert!(fcr1["solvable"].as_bool("solvable")?);
    assert_eq!(fcr1["total_solutions"].as_u64("ts")?, 2);
    assert!(fcr1["verified"].as_bool("ver")?);

    let (cfin2, ofin2, efin2) = cli(&ws_fin, &["solve", "--change", "flip_none"]);
    assert_eq!(cfin2, 1, "stderr={efin2}, stdout={ofin2}");
    let ev_fin2 = load_evidence(&ws_fin, &require_handle(&parse_env(&ofin2)?))?;
    let fcr2 = ev_fin2
        .certificates
        .get("finite_carrier_reconstruction")
        .expect("missing finite_carrier_reconstruction on Refuted")
        .as_obj("fcr2")?;
    assert!(!(fcr2["solvable"].as_bool("solvable")?));
    assert!(fcr2["all_candidates_eliminated"].as_bool("elim")?);
    Ok(())
}

// =========================================================================
// AC11(3) & AC11(4): 最小実現ハンドル → 全 4 コマンド直結・record --on・定理 24.3 所属恒等式
// =========================================================================

#[test]
fn group_e_ac11_3_and_4_minimal_realization_handle_all_four_commands_and_record_on() -> TRes {
    let ws = TempWs::new("e_hankel_4cmds")?;
    // 1D 保存系（x0 = 2, step(x) = x, invariant x - 2 == 0）＋ 2D 線形系（Fibonacci: x'=y, y'=x+y）
    // 保存系で verify --all-words の Established と、非保存 Law での Refuted の両方を確認する
    let schema = r#"
schema LinSys version 1 {
  entity State1 "1D linear state" {
    x: Z "state coordinate";
  }
}
"#;
    let law = r#"
law LLinSys using LinSys {
  operation keep(s: State1) {
    s.x' = s.x;
  }
  invariant required preserved_one(s: State1) {
    s.x == 1
  }
  invariant optional broken_zero(s: State1) {
    s.x == 0
  }
  change shift_to_zero(s: State1, nx: Z) {
    allow s.x = nx cost 1;
  }
}
"#;
    let map = r#"
archmap MLinSys using LinSys {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject st: State1 { x = 5; }
  }
  trace t_good on State1 observing Z by o1 {
    [] => 1;
    [keep] => 1;
    [keep, keep] => 1;
  }
  trace t_short on State1 observing Z by o1 {
    [] => 1;
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    ws.write("src/lib.rs", "pub fn stub() {}\n")?;

    // Step 0: 十分な語長（>= 2N-1 = 1）のトレースから最小実現ハンドルを生成
    let (ch, outh, errh) = cli(
        &ws,
        &["plan-obs", "--from-trace", "t_good", "--max-state-dim", "1"],
    );
    assert_eq!(
        ch, 0,
        "plan-obs --from-trace failed: stderr={errh}, stdout={outh}"
    );
    let env_h = parse_env(&outh)?;
    assert_eq!(env_h.verdict, Verdict::Established);
    let h_mr = require_handle(&env_h);
    let ev_h = load_evidence(&ws, &h_mr)?;
    let mr_cert = ev_h
        .certificates
        .get("minimal_realization")
        .expect("missing certificates.minimal_realization")
        .as_obj("mr")?;
    assert!(mr_cert["verified"].as_bool("ver")?);
    assert_eq!(mr_cert["trace_id"].as_str("tid")?, "t_good");

    // 1. `verify --on <handle> --all-words`（保存 Law -> Established + 定理 24.3 membership cert）
    let (cv1, outv1, errv1) = cli(&ws, &["verify", "--on", &h_mr, "--all-words"]);
    assert_eq!(
        cv1, 0,
        "verify --on --all-words failed: stderr={errv1}, stdout={outv1}"
    );
    let env_v1 = parse_env(&outv1)?;
    assert_eq!(env_v1.verdict, Verdict::Established);
    let ev_v1 = load_evidence(&ws, &require_handle(&env_v1))?;
    assert!(
        ev_v1
            .certificates
            .contains_key("minimal_realization_source")
    );
    let mem_v1 = ev_v1
        .certificates
        .get("uniform_word_length_membership")
        .expect("missing uniform_word_length_membership")
        .as_obj("mem_v1")?;
    assert_eq!(mem_v1["theorem"].as_str("thm")?, "SHIGURE_Thm_24.3_24.4");
    assert!(mem_v1["all_identities_verified"].as_bool("av")?);
    assert!(mem_v1["independent_reevaluation_verified"].as_bool("irv")?);

    // 1b. `verify --on <handle> --all-words --target broken_zero`（不変条件違反 -> Refuted）
    let (cv2, outv2, errv2) = cli(
        &ws,
        &[
            "verify",
            "--on",
            &h_mr,
            "--all-words",
            "--target",
            "broken_zero",
        ],
    );
    assert_eq!(
        cv2, 1,
        "expected Refuted (exit 1), stderr={errv2}, stdout={outv2}"
    );
    assert_eq!(parse_env(&outv2)?.verdict, Verdict::Refuted);

    // 2. `solve --on <handle> --change shift_to_zero --target broken_zero`
    let (cs, outs, errs) = cli(
        &ws,
        &[
            "solve",
            "--on",
            &h_mr,
            "--change",
            "shift_to_zero",
            "--target",
            "broken_zero",
        ],
    );
    assert_eq!(cs, 0, "solve --on failed: stderr={errs}, stdout={outs}");
    let env_s = parse_env(&outs)?;
    assert_eq!(env_s.verdict, Verdict::Established);
    let h_solve = require_handle(&env_s);
    let ev_s = load_evidence(&ws, &h_solve)?;
    assert!(ev_s.certificates.contains_key("minimal_realization_source"));

    // 3. `tla export --on <handle>`（境界あり成功・境界なし exit 65 fail-closed）
    let tla_out = ws.root.join("tla_real_out");
    let (ct_miss, _, _) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--on",
            &h_mr,
            "--out",
            tla_out.to_str().unwrap(),
            "--create-parents",
        ],
    );
    assert_eq!(
        ct_miss, 65,
        "missing --bound on Z realization must fail closed (exit 65)"
    );

    let (ct, outt, errt) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--on",
            &h_mr,
            "--law-module",
            "LLinSys",
            "--bound",
            "x=0..10",
            "--out",
            tla_out.to_str().unwrap(),
            "--create-parents",
        ],
    );
    assert_eq!(
        ct, 0,
        "tla export --on failed: stderr={errt}, stdout={outt}"
    );
    assert_eq!(parse_env(&outt)?.verdict, Verdict::Established);
    assert!(tla_out.join("tla-mapping.json").exists());
    let tla_content = std::fs::read_to_string(tla_out.join("LLinSys_t_good.tla")).unwrap();
    assert!(tla_content.contains("Action_keep"));
    assert!(tla_content.contains("Inv_preserved_one"));

    // 4. `plan-obs --test-cases --on <handle>`
    let (ctc, outtc, errtc) = cli(&ws, &["plan-obs", "--test-cases", "--on", &h_mr]);
    assert_eq!(
        ctc, 0,
        "plan-obs --test-cases --on failed: stderr={errtc}, stdout={outtc}"
    );
    let env_tc = parse_env(&outtc)?;
    assert_eq!(env_tc.verdict, Verdict::Established);
    assert!(!env_tc.candidates.is_empty());
    let ev_tc = load_evidence(&ws, &require_handle(&env_tc))?;
    let tc_cert = ev_tc.certificates["test_cases"].as_obj("tc")?;
    assert_eq!(tc_cert["source"].as_str("src")?, "minimal_realization");
    assert!(tc_cert["all_verified"].as_bool("av")?);

    // 5. 語長不足（< 2N-1 = 3 for max-state-dim 2）-> Undetermined + ハンドル直結は fail-closed
    let (cshort, outshort, errshort) = cli(
        &ws,
        &[
            "plan-obs",
            "--from-trace",
            "t_short",
            "--max-state-dim",
            "2",
        ],
    );
    assert_eq!(
        cshort, 2,
        "short trace must return exit 2 Undetermined, stderr={errshort}, stdout={outshort}"
    );
    let env_short = parse_env(&outshort)?;
    assert_eq!(env_short.verdict, Verdict::Undetermined);
    let h_short = require_handle(&env_short);
    let (cbad, _, _) = cli(&ws, &["verify", "--on", &h_short, "--all-words"]);
    assert_ne!(
        cbad, 0,
        "unverified short-trace handle must be rejected fail-closed"
    );

    // 6. AC11(4): `record --on` の `observed` 非汚染検査（exit 64 拒否）
    let (cpoll1, _, _) = cli(
        &ws,
        &[
            "record",
            "--on",
            &format!("{h_solve}#0"),
            "--mode",
            "observed",
        ],
    );
    assert_eq!(
        cpoll1, 64,
        "`record --on --mode observed` must fail with exit 64"
    );

    let (cpoll2, _, _) = cli(
        &ws,
        &[
            "record",
            "--on",
            &format!("{h_solve}#0"),
            "--snapshot",
            "s0",
        ],
    );
    assert_eq!(
        cpoll2, 64,
        "`record --on` overwriting observed snapshot `s0` must fail with exit 64"
    );

    let (cpoll3, _, _) = cli(
        &ws,
        &["record", "--on", &format!("{h_solve}#0"), "--origin", "o1"],
    );
    assert_eq!(
        cpoll3, 64,
        "`record --on` reusing observed origin `o1` must fail with exit 64"
    );

    // 7. AC11(4): `record --on <solve_handle>#0` および `record --on <hankel_handle>` の正常実体化
    let (cr1, outr1, errr1) = cli(
        &ws,
        &[
            "record",
            "--on",
            &format!("{h_solve}#0"),
            "--snapshot",
            "s_repaired_prop",
            "--origin",
            "orig_repaired_prop",
        ],
    );
    assert_eq!(
        cr1, 0,
        "record --on solve handle failed: stderr={errr1}, stdout={outr1}"
    );
    let (cv_rep, out_rep, err_rep) = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s_repaired_prop",
            "--target",
            "broken_zero",
        ],
    );
    assert_eq!(
        cv_rep, 0,
        "verify repaired proposed snap failed: stderr={err_rep}, stdout={out_rep}"
    );
    assert_eq!(parse_env(&out_rep)?.verdict, Verdict::Established);

    // 元の observed スナップショット s0 (x=5) が汚染されていないことを確認（preserved_two は引き続き Refuted）
    let (cv_orig, out_orig, _) = cli(&ws, &["verify", "--snapshot", "s0"]);
    assert_eq!(
        cv_orig, 1,
        "original observed snapshot s0 must remain unpolluted (x=5 != 2)"
    );
    assert_eq!(parse_env(&out_orig)?.verdict, Verdict::Refuted);

    // 7a でワークスペースが更新されたため、旧ハンドル h_mr は陳腐化（stale_handle / exit 65）で fail-closed 拒否される
    let (cstale, out_stale, _) = cli(
        &ws,
        &[
            "record",
            "--on",
            &h_mr,
            "--snapshot",
            "s_realized_prop",
            "--origin",
            "orig_realized_prop",
        ],
    );
    assert_eq!(
        cstale, 65,
        "stale handle after prior record must be rejected fail-closed (exit 65): stdout={out_stale}"
    );

    // 最新ワークスペース上で最小実現ハンドルを再取得し、proposed スナップショットを実体化 -> preserved_one (x==1) が Established
    let (ch2, outh2, errh2) = cli(
        &ws,
        &["plan-obs", "--from-trace", "t_good", "--max-state-dim", "1"],
    );
    assert_eq!(
        ch2, 0,
        "fresh plan-obs --from-trace failed: stderr={errh2}, stdout={outh2}"
    );
    let h_mr_fresh = require_handle(&parse_env(&outh2)?);
    let (cr2, outr2, errr2) = cli(
        &ws,
        &[
            "record",
            "--on",
            &h_mr_fresh,
            "--snapshot",
            "s_realized_prop",
            "--origin",
            "orig_realized_prop",
        ],
    );
    assert_eq!(
        cr2, 0,
        "record --on hankel handle failed: stderr={errr2}, stdout={outr2}"
    );
    let (cv_real, out_real, err_real) = cli(&ws, &["verify", "--snapshot", "s_realized_prop"]);
    assert_eq!(
        cv_real, 0,
        "verify realized proposed snap failed: stderr={err_real}, stdout={out_real}"
    );
    assert_eq!(parse_env(&out_real)?.verdict, Verdict::Established);

    // 8. 通常 `verify --all-words` でも定理 24.3 所属恒等式証明（uniform_word_length_membership）が出力されること
    let (cv_aw, out_aw, err_aw) = cli(
        &ws,
        &["verify", "--all-words", "--snapshot", "s_realized_prop"],
    );
    assert_eq!(
        cv_aw, 0,
        "standard verify --all-words failed: stderr={err_aw}, stdout={out_aw}"
    );
    let ev_aw = load_evidence(&ws, &require_handle(&parse_env(&out_aw)?))?;
    let mem_aw = ev_aw
        .certificates
        .get("uniform_word_length_membership")
        .expect("missing uniform_word_length_membership on standard verify --all-words")
        .as_obj("mem_aw")?;
    assert_eq!(mem_aw["theorem"].as_str("thm")?, "SHIGURE_Thm_24.3_24.4");

    // 9. minimal_realization 経路の `tla export --on` -> `tla ingest` 正常系＆ダイジェスト改ざん fail-closed (exit 65)
    let (ch3, outh3, errh3) = cli(
        &ws,
        &["plan-obs", "--from-trace", "t_good", "--max-state-dim", "1"],
    );
    assert_eq!(ch3, 0, "stderr={errh3}, stdout={outh3}");
    let h_mr_ing = require_handle(&parse_env(&outh3)?);
    let (cr3, outr3, errr3) = cli(
        &ws,
        &[
            "record",
            "--on",
            &h_mr_ing,
            "--snapshot",
            "realization_t_good",
            "--origin",
            "orig_real_t_good",
        ],
    );
    assert_eq!(
        cr3, 0,
        "materialize realization_t_good failed: stderr={errr3}, stdout={outr3}"
    );
    let log_path = tla_out.join("tlc.log");
    std::fs::write(
        &log_path,
        "TLC2 Version 2.18\nParsing file /tmp/LLinSys_t_good.tla\nModel checking completed. No error has been found.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\nFinished in 00s at (2026-12-27 00:00:00)\n",
    )?;
    let mapping_path = tla_out.join("tla-mapping.json");
    let orig_mapping = std::fs::read_to_string(&mapping_path)?;
    let fake_digest = format!("sha256:{}", "0".repeat(64));
    for key in ["archmap_model_digest", "law_model_digest"] {
        let key_pat = format!("\"{key}\"");
        let kpos = orig_mapping.find(&key_pat).unwrap() + key_pat.len();
        let vstart = orig_mapping[kpos..].find("\"sha256:").unwrap() + kpos + 1;
        let vend = orig_mapping[vstart..].find('"').unwrap() + vstart;
        let mut tampered = orig_mapping.clone();
        tampered.replace_range(vstart..vend, &fake_digest);
        std::fs::write(&mapping_path, &tampered)?;
        let (c_bad, out_bad, _) = cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                mapping_path.to_str().unwrap(),
                "--tlc-log",
                log_path.to_str().unwrap(),
                "--map",
                "maps/m.archmap",
                "--snapshot",
                "tla_mr_bad",
            ],
        );
        assert_eq!(
            c_bad, 65,
            "tampered {key} on minimal_realization mapping must fail closed: {out_bad}"
        );
        assert!(
            out_bad.contains("mapping_digest_mismatch"),
            "expected mapping_digest_mismatch for {key}, got: {out_bad}"
        );
    }
    std::fs::write(&mapping_path, &orig_mapping)?;
    let (c_ing_ok, out_ing_ok, err_ing_ok) = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            mapping_path.to_str().unwrap(),
            "--tlc-log",
            log_path.to_str().unwrap(),
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "tla_mr_ok",
        ],
    );
    assert_eq!(
        c_ing_ok, 0,
        "valid minimal_realization tla ingest must succeed: stderr={err_ing_ok}, stdout={out_ing_ok}"
    );
    assert!(mem_aw["closure_identity_count"].as_u64("cnt")? >= 1);
    assert!(mem_aw["all_identities_verified"].as_bool("av")?);
    Ok(())
}

#[test]
fn group_e_tla_export_realization_rejects_q_domain_fail_closed() -> TRes {
    let ws = TempWs::new("e_hankel_q_tla_reject")?;
    let schema = r#"
schema QLin version 1 {
  entity QState "Q linear state" { x: Q "coord"; }
}
"#;
    let law = r#"
law LQLin using QLin {
  operation keep(s: QState) { s.x' = s.x; }
}
"#;
    let map = r#"
archmap MQLin using QLin {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  trace t_q on QState observing Q by o1 {
    [] => 1/2;
    [keep] => 1/2;
    [keep, keep] => 1/2;
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    let (ch, outh, errh) = cli(
        &ws,
        &["plan-obs", "--from-trace", "t_q", "--max-state-dim", "1"],
    );
    assert_eq!(ch, 0, "stderr={errh}, stdout={outh}");
    let h_mr = require_handle(&parse_env(&outh)?);
    let tla_out = ws.root.join("tla_q_out");
    let (ct, _, _) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--on",
            &h_mr,
            "--bound",
            "x=0..5",
            "--out",
            tla_out.to_str().unwrap(),
            "--create-parents",
        ],
    );
    assert_eq!(
        ct, 69,
        "Q domain realization must fail closed with exit 69 on tla export"
    );
    Ok(())
}

#[test]
fn group_e_top_level_command_count_remains_strictly_16() -> TRes {
    let ws = TempWs::new("e_cmd_count")?;
    let (code, stdout, stderr) = cli(&ws, &["help"]);
    assert_eq!(code, 0, "stderr={stderr}");
    let env = parse_env(&stdout)?;
    assert_eq!(env.verdict, Verdict::Established);
    let cmds = env.findings[0]
        .detail
        .as_obj("help.detail")?
        .get("commands")
        .expect("missing help.detail.commands")
        .as_arr("commands")?;
    assert_eq!(
        cmds.len(),
        16,
        "PRD invariant violated: top-level CLI command count must remain strictly 16"
    );
    Ok(())
}

#[test]
fn group_e_no_cache_byte_exact_determinism() -> TRes {
    let ws = TempWs::new("e_det")?;
    let schema = r#"
schema DetS version 1 {
  entity State1 "state" {
    x: Z "coord";
  }
}
"#;
    let law = r#"
law DetL using DetS {
  operation keep(s: State1) { s.x' = s.x; }
  invariant required preserved_one(s: State1) { s.x == 1 }
  invariant optional broken_zero(s: State1) { s.x == 0 }
  change shift_zero(s: State1, nx: Z) { allow s.x = nx cost 1; }
}
"#;
    let map = r#"
archmap DetM using DetS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 { subject st: State1 { x = 1; } }
  trace t1 on State1 observing Z by o1 {
    [] => 1;
    [keep] => 1;
    [keep, keep] => 1;
  }
  trace t_short_op on State1 observing Z by o1 {
    [] => 1;
    [keep] => 1;
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 語長不足（op あり・len=1 < 2N-1=3）も exit 2 Undetermined で fail-closed
    let (cs, outs, errs) = cli(
        &ws,
        &[
            "plan-obs",
            "--from-trace",
            "t_short_op",
            "--max-state-dim",
            "2",
        ],
    );
    assert_eq!(
        cs, 2,
        "short trace with op must return exit 2: stderr={errs}, stdout={outs}"
    );
    assert_eq!(parse_env(&outs)?.verdict, Verdict::Undetermined);

    // 1. plan-obs --from-trace --no-cache 2 回実行の byte-exact 一致
    let (c1, o1, e1) = cli(
        &ws,
        &[
            "plan-obs",
            "--from-trace",
            "t1",
            "--max-state-dim",
            "1",
            "--no-cache",
        ],
    );
    let (c2, o2, e2) = cli(
        &ws,
        &[
            "plan-obs",
            "--from-trace",
            "t1",
            "--max-state-dim",
            "1",
            "--no-cache",
        ],
    );
    assert_eq!(c1, 0, "stderr={e1}");
    assert_eq!(c2, 0, "stderr={e2}");
    assert_eq!(
        o1, o2,
        "plan-obs --from-trace --no-cache must be byte-exact deterministic"
    );
    let h_mr = require_handle(&parse_env(&o1)?);

    // 2. verify --on <handle> --all-words --no-cache 2 回実行の byte-exact 一致
    let (v1, vo1, ve1) = cli(&ws, &["verify", "--on", &h_mr, "--all-words", "--no-cache"]);
    let (v2, vo2, ve2) = cli(&ws, &["verify", "--on", &h_mr, "--all-words", "--no-cache"]);
    assert_eq!(v1, 0, "stderr={ve1}");
    assert_eq!(v2, 0, "stderr={ve2}");
    assert_eq!(
        vo1, vo2,
        "verify --on --all-words --no-cache must be byte-exact deterministic"
    );

    // 3. solve --on <handle> --no-cache 2 回実行の byte-exact 一致
    let (s1, so1, se1) = cli(
        &ws,
        &[
            "solve",
            "--on",
            &h_mr,
            "--change",
            "shift_zero",
            "--target",
            "broken_zero",
            "--no-cache",
        ],
    );
    let (s2, so2, se2) = cli(
        &ws,
        &[
            "solve",
            "--on",
            &h_mr,
            "--change",
            "shift_zero",
            "--target",
            "broken_zero",
            "--no-cache",
        ],
    );
    assert_eq!(s1, 0, "stderr={se1}");
    assert_eq!(s2, 0, "stderr={se2}");
    assert_eq!(
        so1, so2,
        "solve --on --no-cache must be byte-exact deterministic"
    );
    Ok(())
}

#[test]
fn group_e_r1_audit_regressions_majors_1_to_6() -> TRes {
    // Major 1: 自明担体 (|K| <= 1) で Blocking finding 0 件・next_actions 空・偽の全単射文言なし
    let ws1 = TempWs::new("e_r1_m1_trivial")?;
    let schema1 = r#"
schema TrivS version 1 {
  data Singleton "singleton" { Only "only"; }
  entity A "a" { u: Singleton "u"; }
  entity B "b" { u: Singleton "u"; }
}
"#;
    let law1 = r#"
law TrivL using TrivS {
  operation noop_b(b: B) { b.u' = b.u; }
  expose obs_a(a: A) { reads a.u; }
}
"#;
    let map1 = r#"
archmap TrivM using TrivS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject sa: A { u = Only; }
    subject sb: B { u = Only; }
  }
}
"#;
    ws1.setup_ws(schema1, law1, map1)?;
    let (c1, out1, err1) = cli(&ws1, &["plan-obs", "--op-graph", "--snapshot", "s0"]);
    assert_eq!(c1, 0, "stderr={err1}, stdout={out1}");
    let env1 = parse_env(&out1)?;
    assert_eq!(env1.verdict, Verdict::Established);
    assert!(
        env1.findings.is_empty(),
        "trivial carrier must not emit Blocking findings: {:?}",
        env1.findings
    );
    assert!(
        env1.next_actions.is_empty(),
        "trivial carrier must not emit RecordObservation next_actions: {:?}",
        env1.next_actions
    );
    assert!(
        env1.summary.contains("trivial carrier"),
        "summary must explain vacuous trivial carrier determination: {}",
        env1.summary
    );
    assert!(
        !env1.summary.contains("is bijective"),
        "summary must not falsely claim j is bijective on trivial carrier: {}",
        env1.summary
    );

    // Major 2: 未知の --expose および未知の --law-module は exit 64/65 で fail-closed（F=V(G) へフォールバックしない）
    let (c2a, out2a, _) = cli(
        &ws1,
        &[
            "plan-obs",
            "--op-graph",
            "--snapshot",
            "s0",
            "--expose",
            "nonexistent_expose",
        ],
    );
    assert_eq!(
        c2a, 64,
        "unknown --expose must fail closed with exit 64: stdout={out2a}"
    );
    let (c2b, out2b, _) = cli(
        &ws1,
        &[
            "plan-obs",
            "--op-graph",
            "--snapshot",
            "s0",
            "--law-module",
            "NoSuchLaw",
        ],
    );
    assert_ne!(
        c2b, 0,
        "unknown --law-module must fail closed: stdout={out2b}"
    );

    // Major 3a: 引数付き ADT (`Num(Z)`) は無限担体として `infinite_carrier_out_of_scope` で fail-closed
    let ws3a = TempWs::new("e_r1_m3_adt")?;
    let schema3a = r#"
schema AdtS version 1 {
  data Payload "payload" {
    Num(Z) "numeric payload";
    Empty "empty";
  }
  entity Box "box" {
    p: Payload "payload";
    ok: Bool "ok";
  }
}
"#;
    let law3a = r#"
law AdtL using AdtS {
  correspondence same_box(a: Box -> b: Box) { map a.ok -> b.ok; }
}
"#;
    let map3a = r#"
archmap AdtM using AdtS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s1 by o1 { subject b1: Box { p = Num(1); ok = true; } }
  snapshot s2 by o1 { subject b2: Box { p = Num(1); ok = true; } }
}
"#;
    ws3a.setup_ws(schema3a, law3a, map3a)?;
    let (c3a, out3a, err3a) = cli(
        &ws3a,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "same_box",
            "--snapshots",
            "s1,s2",
        ],
    );
    assert_eq!(c3a, 0, "stderr={err3a}, stdout={out3a}");
    let ev3a = load_evidence(&ws3a, &require_handle(&parse_env(&out3a)?))?;
    let ltr3a = ev3a.certificates["local_table_reconstruction"].as_obj("ltr3a")?;
    assert!(!(ltr3a["applicable"].as_bool("app")?));
    assert_eq!(
        ltr3a["reason_code"].as_str("rc")?,
        "infinite_carrier_out_of_scope"
    );

    // Major 3b: Fp(5) + 多値 enum が忠実に符号化され、total_defined=true かつ偽の入替自己同型が排除される
    let ws3b = TempWs::new("e_r1_m3_fp_enum")?;
    let schema3b = r#"
schema FpEnumS version 1 {
  data Role "role" { Primary "p"; Replica "r"; }
  entity Node "node" {
    tag: Fp(5) "tag";
    role: Role "role";
  }
}
"#;
    let law3b = r#"
law FpEnumL using FpEnumS {
  correspondence same_tag(a: Node -> b: Node) { map a.tag -> b.tag; }
}
"#;
    let map3b = r#"
archmap FpEnumM using FpEnumS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s1 by o1 {
    subject n1: Node { tag = 1 mod 5; role = Primary; }
    subject n2: Node { tag = 2 mod 5; role = Primary; }
    subject n3: Node { tag = 3 mod 5; role = Replica; }
  }
  snapshot s2 by o1 {
    subject n1b: Node { tag = 1 mod 5; role = Primary; }
    subject n2b: Node { tag = 2 mod 5; role = Primary; }
    subject n3b: Node { tag = 3 mod 5; role = Replica; }
  }
}
"#;
    ws3b.setup_ws(schema3b, law3b, map3b)?;
    let (c3b, out3b, err3b) = cli(
        &ws3b,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "same_tag",
            "--snapshots",
            "s1,s2",
        ],
    );
    assert_eq!(c3b, 0, "stderr={err3b}, stdout={out3b}");
    let ev3b = load_evidence(&ws3b, &require_handle(&parse_env(&out3b)?))?;
    let ltr3b = ev3b.certificates["local_table_reconstruction"].as_obj("ltr3b")?;
    assert!(ltr3b["applicable"].as_bool("app")?);
    assert!(ltr3b["consistent"].as_bool("cons")?);
    assert!(
        ltr3b["total_defined"].as_bool("tot")?,
        "multi-value enum + Fp must be total_defined when all fields are known"
    );
    let morphs3b = ltr3b["endomorphisms_and_automorphisms"].as_obj("m3b")?;
    assert_eq!(
        morphs3b["comparison_isomorphism_count"].as_u64("isos")?,
        1,
        "distinct Fp(5) tags (1 vs 2) and roles must have only the identity automorphism (no false swap)"
    );

    // Major 4a: 開条件 (`x == 0/1 && x != 0/1`) の Refuted に矛盾する solvable: true groupoid を出さない
    let ws4a = TempWs::new("e_r1_m4_open")?;
    let schema4a = r#"
schema OpenS version 1 {
  entity P "p" { x: Q "x"; }
}
"#;
    let law4a = r#"
law OpenL using OpenS {
  invariant required eq0(p: P) { p.x == 0/1 }
  invariant required neq0(p: P) { p.x != 0/1 }
  change fix_x(p: P, nx: Q) { allow p.x = nx cost 1; }
}
"#;
    let map4a = r#"
archmap OpenM using OpenS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 { subject p1: P { x = 1/1; } }
}
"#;
    ws4a.setup_ws(schema4a, law4a, map4a)?;
    let (c4a, out4a, err4a) = cli(&ws4a, &["solve", "--change", "fix_x"]);
    assert_eq!(
        c4a, 1,
        "expected Refuted (exit 1), stderr={err4a}, stdout={out4a}"
    );
    let ev4a = load_evidence(&ws4a, &require_handle(&parse_env(&out4a)?))?;
    if let Some(grp) = ev4a.certificates.get("reidentification_groupoid") {
        let g = grp.as_obj("grp")?;
        assert!(
            !(g["solvable"].as_bool("solvable")?),
            "Refuted open-condition problem must never emit solvable=true groupoid cert"
        );
    }

    // Major 4b: Z 域 (`2 * x == 1 && invertible(x)`) の Refuted に Q 持ち上げ solvable: true groupoid を出さない
    let ws4b = TempWs::new("e_r1_m4_z")?;
    let schema4b = r#"
schema ZInvS version 1 {
  entity P "p" { x: Z "x"; }
}
"#;
    let law4b = r#"
law ZInvL using ZInvS {
  invariant required eq_odd(p: P) { 2 * p.x == 1 }
  change fix_z(p: P, nx: Z) { allow p.x = nx cost 1; }
}
"#;
    let map4b = r#"
archmap ZInvM using ZInvS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 { subject p1: P { x = 1; } }
}
"#;
    ws4b.setup_ws(schema4b, law4b, map4b)?;
    let (c4b, out4b, err4b) = cli(&ws4b, &["solve", "--change", "fix_z"]);
    assert_eq!(
        c4b, 1,
        "expected Refuted (exit 1), stderr={err4b}, stdout={out4b}"
    );
    let ev4b = load_evidence(&ws4b, &require_handle(&parse_env(&out4b)?))?;
    assert!(
        !ev4b.certificates.contains_key("reidentification_groupoid"),
        "Z-domain problem must not attach Q-lifted reidentification_groupoid"
    );

    // Major 4c: 5 主体有限担体修復 (5^5 = 3125 > 2048) は truncation を黙殺せず verified=false / truncated=true
    let ws4c = TempWs::new("e_r1_m4_trunc")?;
    let schema4c = r#"
schema FiveS version 1 {
  entity Flag "flag" { a: Bool "a"; }
}
"#;
    let law4c = r#"
law FiveL using FiveS {
  invariant required is_true(f: Flag) { f.a == true }
  change set_all(f: Flag, nv: Bool) { allow f.a = nv cost 1; }
}
"#;
    let map4c = r#"
archmap FiveM using FiveS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject f1: Flag { a = false; }
    subject f2: Flag { a = false; }
    subject f3: Flag { a = false; }
    subject f4: Flag { a = false; }
    subject f5: Flag { a = false; }
  }
}
"#;
    ws4c.setup_ws(schema4c, law4c, map4c)?;
    let (c4c, out4c, err4c) = cli(&ws4c, &["solve", "--change", "set_all"]);
    assert_eq!(c4c, 0, "stderr={err4c}, stdout={out4c}");
    let ev4c = load_evidence(&ws4c, &require_handle(&parse_env(&out4c)?))?;
    let fcr4c = ev4c.certificates["finite_carrier_reconstruction"].as_obj("fcr4c")?;
    assert!(fcr4c["truncated"].as_bool("trunc")?);
    assert!(
        !(fcr4c["verified"].as_bool("ver")?),
        "truncated finite morphism enumeration (5^5 > 2048) must report verified=false"
    );

    // Major 5 + Major 6 + Minor 2: N=1 語長 0 トレース exit 2, tla export 未知 law-module / 未対応 required / unused bound,
    // plan-obs --test-cases --on 引数検査, record --on --mode specification & --branch 拒否
    let ws56 = TempWs::new("e_r1_m5_m6")?;
    let schema56 = r#"
schema S56 version 1 {
  entity State1 "state" { x: Z "x"; }
  entity Other "other" { y: Z "y"; }
}
"#;
    let law56 = r#"
law L56Good using S56 {
  operation keep(s: State1) { s.x' = s.x; }
  invariant required ok_x(s: State1) { s.x == 1 }
  change fix_x(s: State1, nx: Z) { allow s.x = nx cost 1; }
}
law L56Unsup using S56 {
  invariant required foreign_req(o: Other) { o.y >= 0 }
}
"#;
    let map56 = r#"
archmap M56 using S56 {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject st: State1 { x = 0; }
    subject ot: Other { y = 0; }
  }
  trace t_good on State1 observing Z by o1 {
    [] => 1;
    [keep] => 1;
    [keep, keep] => 1;
  }
  trace t_zero_op on State1 observing Z by o1 {
    [] => 1;
  }
}
"#;
    ws56.setup_ws(schema56, law56, map56)?;

    // Major 6(1): N=1 (2N-1=1) に対し語長 0 のみのトレースは exit 2 Undetermined で fail-closed
    let (c6_zero, out6_zero, _) = cli(
        &ws56,
        &[
            "plan-obs",
            "--from-trace",
            "t_zero_op",
            "--max-state-dim",
            "1",
        ],
    );
    assert_eq!(
        c6_zero, 2,
        "N=1 zero-op trace must return exit 2 Undetermined: stdout={out6_zero}"
    );
    assert_eq!(parse_env(&out6_zero)?.verdict, Verdict::Undetermined);

    let (cg, outg, errg) = cli(
        &ws56,
        &["plan-obs", "--from-trace", "t_good", "--max-state-dim", "1"],
    );
    assert_eq!(cg, 0, "stderr={errg}, stdout={outg}");
    let h_mr = require_handle(&parse_env(&outg)?);

    // Major 5(1): tla export --on --law-module NoSuchModule -> fail-closed exit 65
    let out_dir = ws56.root.join("tla_bad");
    let (c5a, out5a, _) = cli(
        &ws56,
        &[
            "tla",
            "export",
            "--on",
            &h_mr,
            "--law-module",
            "NoSuchModule",
            "--bound",
            "x=0..10",
            "--out",
            out_dir.to_str().unwrap(),
            "--create-parents",
        ],
    );
    assert_eq!(
        c5a, 65,
        "unknown --law-module on tla export --on must fail closed (exit 65): stdout={out5a}"
    );

    // Major 5(2): tla export --on --law-module L56Unsup (別エンティティ required 不変条件) -> fail-closed exit 69
    let (c5b, out5b, _) = cli(
        &ws56,
        &[
            "tla",
            "export",
            "--on",
            &h_mr,
            "--law-module",
            "L56Unsup",
            "--bound",
            "x=0..10",
            "--out",
            out_dir.to_str().unwrap(),
            "--create-parents",
        ],
    );
    assert_eq!(
        c5b, 69,
        "unsupported required invariant on tla export --on must fail closed (exit 69): stdout={out5b}"
    );

    // Major 5(3): tla export --on 未使用 --bound -> fail-closed exit 65
    let (c5c, out5c, _) = cli(
        &ws56,
        &[
            "tla",
            "export",
            "--on",
            &h_mr,
            "--bound",
            "x=0..10",
            "--bound",
            "bogus=0..5",
            "--out",
            out_dir.to_str().unwrap(),
            "--create-parents",
        ],
    );
    assert_eq!(
        c5c, 65,
        "unused --bound on tla export --on must fail closed (exit 65): stdout={out5c}"
    );

    // Major 6(2): plan-obs --test-cases --on に未知 --law-module や非対応 --snapshot を渡すと fail-closed
    let (c6_lm, out6_lm, _) = cli(
        &ws56,
        &[
            "plan-obs",
            "--test-cases",
            "--on",
            &h_mr,
            "--law-module",
            "NoSuchLaw",
        ],
    );
    assert_ne!(
        c6_lm, 0,
        "unknown --law-module on plan-obs --test-cases --on must fail closed: stdout={out6_lm}"
    );
    let (c6_snap, out6_snap, _) = cli(
        &ws56,
        &[
            "plan-obs",
            "--test-cases",
            "--on",
            &h_mr,
            "--snapshot",
            "s0",
        ],
    );
    assert_eq!(
        c6_snap, 64,
        "--snapshot on plan-obs --test-cases --on <mr> must fail closed (exit 64): stdout={out6_snap}"
    );

    // Minor 2 + Minor 5: record --on --mode specification および --branch は exit 64 拒否
    let (c_spec, out_spec, _) = cli(&ws56, &["record", "--on", &h_mr, "--mode", "specification"]);
    assert_eq!(
        c_spec, 64,
        "record --on --mode specification must be rejected (exit 64): stdout={out_spec}"
    );
    let (c_br, out_br, _) = cli(&ws56, &["record", "--on", &h_mr, "--branch", "b1"]);
    assert_eq!(
        c_br, 64,
        "record --on --branch must be rejected (exit 64): stdout={out_br}"
    );
    Ok(())
}

#[test]
fn group_e_r2_audit_regressions_majors_1_to_3() -> TRes {
    // Major 1 (R2): 全主体で `healthy = missing` のとき `total_defined=false` かつ `endomorphisms_and_automorphisms=null`
    let ws1 = TempWs::new("e_r2_m1_all_missing")?;
    let schema1 = r#"
schema AllMissS version 1 {
  data Role "role" { Primary "p"; Replica "r"; }
  entity Node "node" {
    role: Role "role";
    healthy: Bool "health";
  }
}
"#;
    let law1 = r#"
law AllMissL using AllMissS {
  correspondence same_role(a: Node -> b: Node) { map a.role -> b.role; }
}
"#;
    let map1 = r#"
archmap AllMissM using AllMissS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s1 by o1 {
    subject n1: Node { role = Primary; healthy = missing; }
    subject n2: Node { role = Replica; healthy = missing; }
  }
  snapshot s2 by o1 {
    subject n1b: Node { role = Primary; healthy = missing; }
    subject n2b: Node { role = Replica; healthy = missing; }
  }
}
"#;
    ws1.setup_ws(schema1, law1, map1)?;
    let (c1, out1, err1) = cli(
        &ws1,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "same_role",
            "--snapshots",
            "s1,s2",
        ],
    );
    assert_eq!(c1, 0, "stderr={err1}, stdout={out1}");
    let ev1 = load_evidence(&ws1, &require_handle(&parse_env(&out1)?))?;
    let ltr1 = ev1.certificates["local_table_reconstruction"].as_obj("ltr1")?;
    assert!(
        !(ltr1["total_defined"].as_bool("tot")?),
        "all-missing field `healthy` must produce total_defined=false"
    );
    assert!(
        !ltr1["missing_entries"].as_arr("me")?.is_empty(),
        "all-missing field `healthy` must be listed in missing_entries"
    );
    assert!(
        matches!(
            ltr1["endomorphisms_and_automorphisms"],
            archsig_ir::WireJson::Null
        ),
        "partial table with missing_entries must not enumerate morphisms: {:?}",
        ltr1["endomorphisms_and_automorphisms"]
    );

    // Major 2 (R2) + Minor 2 + Minor 5: `verify --on <mr> --all-words --dual-probe` が
    // SafeSchemeDualCounterexampleWord を 1 件以上出力（0-finding REFUTED にならない）
    let ws2 = TempWs::new("e_r2_m2_dual")?;
    let schema2 = r#"
schema DualS version 1 {
  entity State1 "state" { x: Z "x"; }
}
"#;
    let law2 = r#"
law DualL using DualS {
  operation keep(s: State1) { s.x' = s.x; }
  invariant required preserved_one(s: State1) { s.x == 1 }
}
"#;
    let map2 = r#"
archmap DualM using DualS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 { subject st: State1 { x = 1; } }
  trace t1 on State1 observing Z by o1 {
    [] => 1;
    [keep] => 1;
    [keep, keep] => 1;
  }
}
"#;
    ws2.setup_ws(schema2, law2, map2)?;
    let (ch, outh, errh) = cli(
        &ws2,
        &["plan-obs", "--from-trace", "t1", "--max-state-dim", "1"],
    );
    assert_eq!(ch, 0, "stderr={errh}, stdout={outh}");
    let h_mr = require_handle(&parse_env(&outh)?);

    let (cd, outd, errd) = cli(
        &ws2,
        &["verify", "--on", &h_mr, "--all-words", "--dual-probe"],
    );
    assert_eq!(
        cd, 1,
        "dual probe on x == 1 must detect tangent obstruction (exit 1): stderr={errd}, stdout={outd}"
    );
    let env_d = parse_env(&outd)?;
    assert_eq!(env_d.verdict, Verdict::Refuted);
    assert!(
        env_d.findings.iter().any(|f| {
            f.code
                == archsig_ir::FindingCode::Domain(
                    archsig_ir::DomainFindingCode::SafeSchemeDualCounterexampleWord,
                )
        }),
        "dual probe Refuted must include SafeSchemeDualCounterexampleWord finding (not 0 findings): {:?}",
        env_d.findings
    );

    // Minor 2: `<mr>#99` は共通デコーダ / ハンドル検証で exit 65 拒否
    let (c_idx, out_idx, _) = cli(
        &ws2,
        &["verify", "--on", &format!("{h_mr}#99"), "--all-words"],
    );
    assert_eq!(
        c_idx, 65,
        "verify --on <mr>#99 must be rejected fail-closed (exit 65): stdout={out_idx}"
    );

    // Minor 5: `record --on <mr> --extends s0` は exit 64 拒否
    let (c_ext, out_ext, _) = cli(&ws2, &["record", "--on", &h_mr, "--extends", "s0"]);
    assert_eq!(
        c_ext, 64,
        "record --on <mr> --extends must be rejected (exit 64): stdout={out_ext}"
    );

    // Major 3 (R2): 2 メンバー統合＋`Ref<Node>` を持つ `compose --assemble` -> `record --on` -> `verify`
    let ws3 = TempWs::new("e_r2_m3_ref_remap")?;
    let schema3 = r#"
schema RefAsmS version 1 {
  entity Node "node" {
    key: Z "key";
    partner: Ref<Node> "partner";
    extra: Bool "extra";
  }
}
"#;
    let law3 = r#"
law RefAsmL using RefAsmS {
  correspondence same_key(a: Node -> b: Node) { map a.key -> b.key; }
  invariant optional partner_extra_ok(n: Node) { n.partner.extra == true }
}
"#;
    let map3 = r#"
archmap RefAsmM using RefAsmS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s_a by o1 {
    subject a1: Node { key = 1; partner = b1; extra = true; }
    subject b1: Node { key = 2; partner = a1; extra = missing; }
  }
  snapshot s_b by o1 {
    subject a2: Node { key = 1; partner = missing; extra = true; }
    subject b2: Node { key = 2; partner = missing; extra = true; }
  }
}
"#;
    ws3.setup_ws(schema3, law3, map3)?;
    ws3.write("src/lib.rs", "pub fn stub() {}\n")?;
    let (ca, outa, erra) = cli(
        &ws3,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "same_key",
            "--snapshots",
            "s_a,s_b",
        ],
    );
    assert_eq!(
        ca, 0,
        "compose --assemble failed: stderr={erra}, stdout={outa}"
    );
    let h_asm = require_handle(&parse_env(&outa)?);

    let (cr, outr, errr) = cli(
        &ws3,
        &[
            "record",
            "--on",
            &format!("{h_asm}#0"),
            "--snapshot",
            "s_prop",
            "--origin",
            "orig_prop",
        ],
    );
    assert_eq!(
        cr, 0,
        "record --on compose handle failed: stderr={errr}, stdout={outr}"
    );

    // 元の observed スナップショット s_a では b1.extra=missing のため Undetermined (exit 2)
    let (cv_a, outv_a, _) = cli(
        &ws3,
        &[
            "verify",
            "--snapshot",
            "s_a",
            "--target",
            "partner_extra_ok",
        ],
    );
    assert_eq!(
        cv_a, 2,
        "original s_a must remain Undetermined on partner_extra_ok: stdout={outv_a}"
    );

    // 実体化済み proposed スナップショット s_prop では partner が統合済みローカル主体 (extra=true) へ
    // 再マップされているため Established (exit 0)
    let (cv, outv, errv) = cli(
        &ws3,
        &[
            "verify",
            "--snapshot",
            "s_prop",
            "--target",
            "partner_extra_ok",
        ],
    );
    assert_eq!(
        cv, 0,
        "verify on materialized assembled snapshot must succeed via remapped local Ref<Node>: stderr={errv}, stdout={outv}"
    );
    assert_eq!(parse_env(&outv)?.verdict, Verdict::Established);
    Ok(())
}

#[test]
fn group_e_r3_audit_regressions_majors_1_and_2() -> TRes {
    // Major 1a (R3): 複数エンティティ型（Order + Shipment）完全観測 compose --assemble が
    // 偽の missing_entries を出さず total_defined=true & comparison_isomorphism_count=1 となること
    let ws1a = TempWs::new("e_r3_m1a_multi_entity")?;
    let schema1a = r#"
schema MultiEntS version 1 {
  entity Order "order" {
    key: Fp(5) "key";
    paid: Bool "paid";
  }
  entity Shipment "shipment" {
    key: Fp(5) "key";
    dispatched: Bool "dispatched";
  }
}
"#;
    let law1a = r#"
law MultiEntL using MultiEntS {
  correspondence same_order(a: Order -> b: Order) { map a.key -> b.key; }
}
"#;
    let map1a = r#"
archmap MultiEntM using MultiEntS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s1 by o1 {
    subject o1: Order { key = 1 mod 5; paid = true; }
  }
  snapshot s2 by o1 {
    subject o2: Order { key = 1 mod 5; paid = true; }
    subject sh1: Shipment { key = 1 mod 5; dispatched = true; }
  }
}
"#;
    ws1a.setup_ws(schema1a, law1a, map1a)?;
    let (c1a, out1a, err1a) = cli(
        &ws1a,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "same_order",
            "--snapshots",
            "s1,s2",
        ],
    );
    assert_eq!(c1a, 0, "stderr={err1a}, stdout={out1a}");
    let ev1a = load_evidence(&ws1a, &require_handle(&parse_env(&out1a)?))?;
    let ltr1a = ev1a.certificates["local_table_reconstruction"].as_obj("ltr1a")?;
    assert!(ltr1a["applicable"].as_bool("app")?);
    assert!(ltr1a["consistent"].as_bool("cons")?);
    assert!(
        ltr1a["total_defined"].as_bool("tot")?,
        "fully observed multi-entity assemble must be total_defined=true: {:?}",
        ltr1a["missing_entries"]
    );
    assert!(ltr1a["missing_entries"].as_arr("me")?.is_empty());
    let m1a = ltr1a["endomorphisms_and_automorphisms"].as_obj("m1a")?;
    assert_eq!(m1a["comparison_isomorphism_count"].as_u64("isos")?, 1);
    assert!(m1a["verified"].as_bool("ver")?);

    // Major 1b (R3): 同名フィールドを持つ異エンティティ型 (A.flag / B.flag) 間で偽のクロスソート同型が出ないこと
    let ws1b = TempWs::new("e_r3_m1b_cross_sort")?;
    let schema1b = r#"
schema CrossSortS version 1 {
  entity A "a" { flag: Bool "flag"; }
  entity B "b" { flag: Bool "flag"; }
}
"#;
    let law1b = r#"
law CrossSortL using CrossSortS {
  correspondence same_a(x: A -> y: A) { map x.flag -> y.flag; }
}
"#;
    let map1b = r#"
archmap CrossSortM using CrossSortS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s1 by o1 { subject a1: A { flag = true; } }
  snapshot s2 by o1 {
    subject a2: A { flag = true; }
    subject b1: B { flag = true; }
  }
}
"#;
    ws1b.setup_ws(schema1b, law1b, map1b)?;
    let (c1b, out1b, err1b) = cli(
        &ws1b,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "same_a",
            "--snapshots",
            "s1,s2",
        ],
    );
    assert_eq!(c1b, 0, "stderr={err1b}, stdout={out1b}");
    let ev1b = load_evidence(&ws1b, &require_handle(&parse_env(&out1b)?))?;
    let ltr1b = ev1b.certificates["local_table_reconstruction"].as_obj("ltr1b")?;
    assert!(ltr1b["total_defined"].as_bool("tot")?);
    let m1b = ltr1b["endomorphisms_and_automorphisms"].as_obj("m1b")?;
    assert_eq!(
        m1b["comparison_isomorphism_count"].as_u64("isos")?,
        1,
        "distinct entity sorts A and B with identical Bool field must not swap (only identity iso)"
    );

    // Major 1c (R3): 統合対象スナップショット外への SubjectRef (`@s0_ext/e1`) は external_ref_out_of_scope で fail-closed
    let ws1c = TempWs::new("e_r3_m1c_ext_ref")?;
    let schema1c = r#"
schema ExtRefS version 1 {
  entity Ext "ext" { ok: Bool "ok"; }
  entity Node "node" {
    key: Fp(5) "key";
    target: Ref<Ext> "target";
  }
}
"#;
    let law1c = r#"
law ExtRefL using ExtRefS {
  correspondence same_n(a: Node -> b: Node) { map a.key -> b.key; }
}
"#;
    let map1c = r#"
archmap ExtRefM using ExtRefS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0_ext by o1 { subject e1: Ext { ok = true; } }
  snapshot s1 by o1 { subject n1: Node { key = 1 mod 5; target = @s0_ext/e1; } }
  snapshot s2 by o1 { subject n2: Node { key = 1 mod 5; target = @s0_ext/e1; } }
}
"#;
    ws1c.setup_ws(schema1c, law1c, map1c)?;
    let (c1c, out1c, err1c) = cli(
        &ws1c,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "same_n",
            "--snapshots",
            "s1,s2",
        ],
    );
    assert_eq!(c1c, 0, "stderr={err1c}, stdout={out1c}");
    let ev1c = load_evidence(&ws1c, &require_handle(&parse_env(&out1c)?))?;
    let ltr1c = ev1c.certificates["local_table_reconstruction"].as_obj("ltr1c")?;
    assert!(!(ltr1c["applicable"].as_bool("app")?));
    assert_eq!(
        ltr1c["reason_code"].as_str("rc")?,
        "external_ref_out_of_scope"
    );

    // Major 2 (R3): 複数スナップショット存在時に `--snapshot` 未指定の `plan-obs --op-graph` は
    // 静的 Law 単独解析へフォールバックせず exit 64 で fail-closed 拒否されること
    let ws2 = TempWs::new("e_r3_m2_ambig_snap")?;
    let schema2 = r#"
schema AmbS version 1 {
  entity V0 "v0" { flag: Bool "flag"; }
  entity V1 "v1" { flag: Bool "flag"; }
  entity V2 "v2" { flag: Bool "flag"; }
}
"#;
    let law2 = r#"
law AmbL using AmbS {
  operation e01(a: V0, b: V1) { a.flag' = a.flag; b.flag' = b.flag; }
  operation e12(b: V1, c: V2) { b.flag' = b.flag; c.flag' = c.flag; }
  expose obs_v0(a: V0) { reads a.flag; }
  expose obs_v1(b: V1) { reads b.flag; }
  expose obs_v2(c: V2) { reads c.flag; }
}
"#;
    let map2 = r#"
archmap AmbM using AmbS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s1 by o1 {
    subject n0: V0 { flag = true; }
    subject n1: V1 { flag = missing; }
    subject n2: V2 { flag = true; }
  }
  snapshot s2 by o1 {
    subject n0: V0 { flag = true; }
    subject n1: V1 { flag = true; }
    subject n2: V2 { flag = true; }
  }
}
"#;
    ws2.setup_ws(schema2, law2, map2)?;
    let (c2_ambig, out2_ambig, _) = cli(&ws2, &["plan-obs", "--op-graph"]);
    assert_eq!(
        c2_ambig, 64,
        "ambiguous multi-snapshot workspace without --snapshot must fail closed (exit 64), not fall back to Established: stdout={out2_ambig}"
    );
    let (c2_s1, out2_s1, _) = cli(&ws2, &["plan-obs", "--op-graph", "--snapshot", "s1"]);
    assert_eq!(
        c2_s1, 1,
        "explicit --snapshot s1 with missing middle n1.flag must return Refuted (exit 1): stdout={out2_s1}"
    );
    let (c2_s2, out2_s2, _) = cli(&ws2, &["plan-obs", "--op-graph", "--snapshot", "s2"]);
    assert_eq!(
        c2_s2, 0,
        "explicit --snapshot s2 with all flags observed must return Established (exit 0): stdout={out2_s2}"
    );
    Ok(())
}

#[test]
fn group_e_r4_audit_regressions_majors_1_2_and_3() -> Result<(), Box<dyn std::error::Error>> {
    // Major 1 (R4): `record --on` が Unit / Option (none, some) / Set / Map / Text を
    // 正規 `.archmap` 構文として実体化し、後続 `verify` を通過すること
    let ws1 = TempWs::new("e_r4_m1_dsl_values")?;
    ws1.write("src/lib.rs", "pub fn stub() {}\n")?;
    let schema1 = r#"
schema RichS version 1 {
  entity Item "item" {
    key: Fp(5) "key";
    u: Unit "u";
    opt_a: Option<Bool> "opt_a";
    opt_b: Option<Bool> "opt_b";
    tags: Set<Z> "tags";
    tbl: Map<Bool, Bool> "tbl";
    note: Text "note";
  }
}
"#;
    let law1 = r#"
law RichL using RichS {
  correspondence same_item(a: Item -> b: Item) { map a.key -> b.key; }
  invariant required ok_item(x: Item) { x.opt_b == some(true) }
}
"#;
    let map1 = r#"
archmap RichM using RichS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s1 by o1 {
    subject i1: Item {
      key = 1 mod 5;
      u = unit;
      opt_a = none;
      opt_b = some(true);
      tags = {1, 2};
      tbl = map {true => true, false => false};
      note = "line1\n\"quoted\"";
    }
  }
  snapshot s2 by o1 {
    subject i2: Item {
      key = 1 mod 5;
      u = unit;
      opt_a = none;
      opt_b = some(true);
      tags = {1, 2};
      tbl = map {true => true, false => false};
      note = "line1\n\"quoted\"";
    }
  }
}
"#;
    ws1.setup_ws(schema1, law1, map1)?;
    let (c_asm, out_asm, err_asm) = cli(
        &ws1,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "same_item",
            "--snapshots",
            "s1,s2",
        ],
    );
    assert_eq!(c_asm, 0, "stderr={err_asm}, stdout={out_asm}");
    let h_asm = require_handle(&parse_env(&out_asm)?);
    let (c_rec, out_rec, err_rec) = cli(
        &ws1,
        &[
            "record",
            "--on",
            &format!("{h_asm}#0"),
            "--snapshot",
            "s_rich_prop",
        ],
    );
    assert_eq!(c_rec, 0, "stderr={err_rec}, stdout={out_rec}");
    let (c_ver, out_ver, err_ver) = cli(&ws1, &["verify", "--snapshot", "s_rich_prop"]);
    assert_eq!(c_ver, 0, "stderr={err_ver}, stdout={out_ver}");

    // Major 2 (R4): `record --on <solve-handle>#0 --extends <別スナップショット>` は
    // ハンドルの検証済みベーススナップショットとの不一致を exit 64 (`snapshot_mismatch`) で拒否すること
    let ws2 = TempWs::new("e_r4_m2_extends_mismatch")?;
    ws2.write("src/lib.rs", "pub fn stub() {}\n")?;
    let schema2 = r#"
schema ExtS version 1 {
  entity Counter "counter" {
    x: Z "x";
    y: Z "y";
  }
}
"#;
    let law2 = r#"
law ExtL using ExtS {
  invariant required sum_five(c: Counter) { c.x + c.y == 5 }
  change fix_x(c: Counter, nx: Z) { allow c.x = nx; }
}
"#;
    let map2 = r#"
archmap ExtM using ExtS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s1 by o1 { subject a: Counter { x = 1; y = 2; } }
  snapshot s2 by o1 { subject a: Counter { x = 10; y = 20; } }
}
"#;
    ws2.setup_ws(schema2, law2, map2)?;
    let (c_sol, out_sol, err_sol) = cli(&ws2, &["solve", "--change", "fix_x", "--snapshot", "s1"]);
    assert_eq!(c_sol, 0, "stderr={err_sol}, stdout={out_sol}");
    let h_sol = require_handle(&parse_env(&out_sol)?);
    let (c_mis, out_mis, _) = cli(
        &ws2,
        &[
            "record",
            "--on",
            &format!("{h_sol}#0"),
            "--extends",
            "s2",
            "--snapshot",
            "s_bad_ext",
        ],
    );
    assert_eq!(
        c_mis, 64,
        "mismatched --extends s2 on s1 solve handle must fail closed (exit 64): stdout={out_mis}"
    );
    let (c_ok, out_ok, err_ok) = cli(
        &ws2,
        &[
            "record",
            "--on",
            &format!("{h_sol}#0"),
            "--extends",
            "s1",
            "--snapshot",
            "s_ok_ext",
        ],
    );
    assert_eq!(c_ok, 0, "stderr={err_ok}, stdout={out_ok}");
    let (c_v2, out_v2, err_v2) = cli(&ws2, &["verify", "--snapshot", "s_ok_ext"]);
    assert_eq!(c_v2, 0, "stderr={err_v2}, stdout={out_v2}");

    // Major 3 (R4): 同名 Bool フィールドを持つ異種 2 エンティティ (A.flag, B.flag) の有限修復で
    // sol_0 (A=true, B=false) と sol_1 (A=false, B=true) の間に偽のクロスソート比較同型が出ないこと
    let ws3 = TempWs::new("e_r4_m3_cross_sort_finite")?;
    let schema3 = r#"
schema MultiFinS version 1 {
  entity A "a" { flag: Bool "flag"; }
  entity B "b" { flag: Bool "flag"; }
}
"#;
    let law3 = r#"
law MultiFinL using MultiFinS {
  invariant required diff_flags(a: A, b: B) { a.flag != b.flag }
  change flip_both(a: A, b: B, fa: Bool, fb: Bool) {
    allow a.flag = fa;
    allow b.flag = fb;
  }
}
"#;
    let map3 = r#"
archmap MultiFinM using MultiFinS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject a1: A { flag = false; }
    subject b1: B { flag = false; }
  }
}
"#;
    ws3.setup_ws(schema3, law3, map3)?;
    let (c_fin, out_fin, err_fin) = cli(&ws3, &["solve", "--change", "flip_both"]);
    assert_eq!(c_fin, 0, "stderr={err_fin}, stdout={out_fin}");
    let ev3 = load_evidence(&ws3, &require_handle(&parse_env(&out_fin)?))?;
    let fcr = ev3.certificates["finite_carrier_reconstruction"].as_obj("fcr")?;
    assert!(fcr["applicable"].as_bool("app")?);
    assert_eq!(fcr["model_scope"].as_str("ms")?, "repair_assignments");
    assert_eq!(fcr["models_compared"].as_u64("mc")?, 2);
    let pairs = fcr["pairwise_comparisons"].as_arr("pairs")?;
    let mut off_diag_checked = 0usize;
    for p in pairs {
        let po = p.as_obj("pair")?;
        let from = po["from"].as_str("from")?;
        let to = po["to"].as_str("to")?;
        if from != to {
            off_diag_checked += 1;
            assert_eq!(
                po["comparison_isomorphism_count"].as_u64("iso")?,
                0,
                "cross-sort swap between {from} and {to} must NOT be a comparison isomorphism"
            );
        }
    }
    assert_eq!(off_diag_checked, 2);
    Ok(())
}

#[test]
fn group_e_r5_audit_regressions_majors_1_and_2() -> Result<(), Box<dyn std::error::Error>> {
    // Major 1 (R5): 同名エンティティを持つ 2 スキーマ (SchemaA.State / SchemaB.State) で
    // 修飾名の接頭辞剥離によるクロススキーマ汚染や未知修飾名の誤受理が起きないこと
    let ws1 = TempWs::new("e_r5_m1_qualified_sort")?;
    ws1.write("src/lib.rs", "pub fn stub() {}\n")?;
    ws1.write(
        "schemas/sa.atoms",
        r#"
schema SchemaA version 1 {
  entity State "a state" { x: Z "x"; }
}
"#,
    )?;
    ws1.write(
        "schemas/sb.atoms",
        r#"
schema SchemaB version 1 {
  entity State "b state" { x: Z "x"; }
}
"#,
    )?;
    ws1.write(
        "laws/l.law",
        r#"
law MultiSchemaL using SchemaA, SchemaB {
  operation step_a(s: SchemaA.State) { s.x' = s.x; }
  invariant required a_matches_two(a: SchemaA.State) { a.x == 2 }
  invariant required b_stays_five(b: SchemaB.State) { b.x == 5 }
  change fix_a(a: SchemaA.State, nx: Z) { allow a.x = nx; }
}
"#,
    )?;
    ws1.write(
        "maps/m.archmap",
        r#"
archmap MultiSchemaM using SchemaA, SchemaB {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject a1: SchemaA.State { x = 0; }
    subject b1: SchemaB.State { x = 5; }
  }
  trace t_a on SchemaA.State observing Z by o1 {
    [] => 1;
    [step_a] => 1;
    [step_a, step_a] => 1;
  }
}
"#,
    )?;
    ws1.write(
        "archsig.workspace",
        r#"workspace MultiSchemaWs {
  root ".";
  schemas ["schemas/sa.atoms", "schemas/sb.atoms"];
  laws ["laws/l.law"];
  maps ["maps/m.archmap"];
}
"#,
    )?;

    let (c_tr, out_tr, err_tr) = cli(&ws1, &["plan-obs", "--from-trace", "t_a"]);
    assert_eq!(c_tr, 0, "stderr={err_tr}, stdout={out_tr}");
    let h_mr = require_handle(&parse_env(&out_tr)?);

    // `solve --on H` は SchemaA.State のみへ適用し、SchemaB.State (b1.x = 5) を汚染しない
    let (c_sol, out_sol, err_sol) = cli(
        &ws1,
        &[
            "solve",
            "--on",
            &h_mr,
            "--change",
            "fix_a",
            "--snapshot",
            "s0",
        ],
    );
    assert_eq!(
        c_sol, 0,
        "solve --on MR must not overwrite SchemaB.State b1.x=5 (otherwise b_stays_five fails): stderr={err_sol}, stdout={out_sol}"
    );

    // 存在しない修飾名 `NoSuchSchema.State` は接頭辞剥離で `SchemaA.State` に誤一致せず exit 64
    let (c_ver_bad, out_ver_bad, _) = cli(
        &ws1,
        &[
            "verify",
            "--on",
            &h_mr,
            "--all-words",
            "--entity",
            "NoSuchSchema.State",
        ],
    );
    assert_eq!(
        c_ver_bad, 64,
        "verify --on MR --entity NoSuchSchema.State must fail closed (exit 64): stdout={out_ver_bad}"
    );

    let out_tla = ws1.root.join("tla_out_bad");
    let (c_tla_bad, out_tla_bad, _) = cli(
        &ws1,
        &[
            "tla",
            "export",
            "--on",
            &h_mr,
            "--subject",
            "NoSuchSchema.State",
            "--bound",
            "x=0..5",
            "--out",
            &out_tla.display().to_string(),
        ],
    );
    assert_eq!(
        c_tla_bad, 64,
        "tla export --on MR --subject NoSuchSchema.State must fail closed (exit 64): stdout={out_tla_bad}"
    );

    // Major 2 (R5): `solve --on <handle>` と `plan-obs --test-cases --on <handle>` が
    // 同名異型主体（s1: A.x: Z vs s2: B.x: Bool）へのクロススナップショット適用を
    // exit 64 (`snapshot_mismatch`) で fail-closed 拒否すること
    let ws2 = TempWs::new("e_r5_m2_cross_snap_type")?;
    let schema2 = r#"
schema CrossTyS version 1 {
  entity A "a" { x: Z "x"; }
  entity B "b" { x: Bool "x"; }
}
"#;
    let law2 = r#"
law CrossTyL using CrossTyS {
  invariant required a_is_five(a: A) { a.x == 5 }
  invariant required b_is_true(b: B) { b.x == true }
  change fix_a(a: A, nx: Z) { allow a.x = nx; }
  change fix_b(b: B, nb: Bool) { allow b.x = nb; }
}
"#;
    let map2 = r#"
archmap CrossTyM using CrossTyS {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s1 by o1 { subject item: A { x = 1; } }
  snapshot s2 by o1 { subject item: B { x = false; } }
}
"#;
    ws2.setup_ws(schema2, law2, map2)?;
    let (c_s1, out_s1, err_s1) = cli(&ws2, &["solve", "--change", "fix_a", "--snapshot", "s1"]);
    assert_eq!(c_s1, 0, "stderr={err_s1}, stdout={out_s1}");
    let h_s1 = require_handle(&parse_env(&out_s1)?);

    let (c_sol_mis, out_sol_mis, _) = cli(
        &ws2,
        &[
            "solve",
            "--on",
            &format!("{h_s1}#0"),
            "--change",
            "fix_b",
            "--snapshot",
            "s2",
        ],
    );
    assert_eq!(
        c_sol_mis, 64,
        "solve --on cross-snapshot type mismatch must fail closed (exit 64): stdout={out_sol_mis}"
    );

    let (c_tc_mis, out_tc_mis, _) = cli(
        &ws2,
        &[
            "plan-obs",
            "--test-cases",
            "--on",
            &format!("{h_s1}#0"),
            "--snapshot",
            "s2",
        ],
    );
    assert_eq!(
        c_tc_mis, 64,
        "plan-obs --test-cases --on cross-snapshot type mismatch must fail closed (exit 64): stdout={out_tc_mis}"
    );
    Ok(())
}
