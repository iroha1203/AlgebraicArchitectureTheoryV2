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
