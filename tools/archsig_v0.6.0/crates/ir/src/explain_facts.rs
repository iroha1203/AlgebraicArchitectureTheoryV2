//! `EvidenceDoc` 補完・`archsig explain` 用の観測事実抽出・適用条件補完・バックエンド理由記述。

use crate::codes::{BackendKind, ProofScopeKind};
use crate::envelope::ApplicabilityCheck;
use crate::ir_digest::format_ir_value;
use crate::json_wire::{WireJson, WireJsonObject};
use crate::model::{FieldState, UnifiedIr};
use std::collections::{BTreeMap, BTreeSet};

const MAX_EVIDENCE_FACTS: usize = 256;

fn collect_target_snapshots(ir: &UnifiedIr, inputs: &WireJson) -> Vec<String> {
    let mut picked = BTreeSet::new();
    if let WireJson::Obj(map) = inputs {
        for key in ["snapshot", "snapshots", "base", "target", "candidate"] {
            if let Some(v) = map.get(key) {
                match v {
                    WireJson::Str(s) if ir.object_model.snapshots.contains_key(s) => {
                        picked.insert(s.clone());
                    }
                    WireJson::Arr(items) => {
                        for item in items {
                            if let WireJson::Str(s) = item
                                && ir.object_model.snapshots.contains_key(s)
                            {
                                picked.insert(s.clone());
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    if picked.is_empty() {
        ir.object_model.snapshots.keys().cloned().collect()
    } else {
        picked.into_iter().collect()
    }
}

/// 計算対象スナップショットから `FieldState::Known` の観測事実＋出典メタ情報を収集する。
pub fn collect_observed_facts_for_inputs(
    ir: &UnifiedIr,
    inputs: &WireJson,
) -> (Vec<WireJson>, bool, usize) {
    let snapshots = collect_target_snapshots(ir, inputs);
    let mut facts = Vec::new();
    let mut total = 0usize;

    for snap_id in &snapshots {
        let Some(snap) = ir.object_model.snapshots.get(snap_id) else {
            continue;
        };
        for (subj_id, subj) in &snap.subjects {
            for (field_name, state) in &subj.fields {
                let FieldState::Known {
                    value, provenance, ..
                } = state
                else {
                    continue;
                };
                total += 1;
                if facts.len() < MAX_EVIDENCE_FACTS {
                    let mut map = WireJsonObject::new();
                    map.insert("snapshot".to_owned(), WireJson::Str(snap_id.clone()));
                    map.insert("subject".to_owned(), WireJson::Str(subj_id.clone()));
                    map.insert("field".to_owned(), WireJson::Str(field_name.clone()));
                    map.insert("value".to_owned(), WireJson::Str(format_ir_value(value)));
                    map.insert(
                        "origin_id".to_owned(),
                        WireJson::Str(provenance.origin_id.clone()),
                    );
                    map.insert(
                        "origin_mode".to_owned(),
                        WireJson::Str(provenance.origin_mode.as_str().to_owned()),
                    );
                    map.insert(
                        "origin_kind".to_owned(),
                        WireJson::Str(provenance.origin_kind.as_str().to_owned()),
                    );
                    if let Some(p) = &provenance.anchor_path {
                        map.insert("path".to_owned(), WireJson::Str(p.clone()));
                    }
                    if let Some(ls) = provenance.line_start {
                        map.insert("line_start".to_owned(), WireJson::Nat(ls as u64));
                    }
                    if let Some(le) = provenance.line_end {
                        map.insert("line_end".to_owned(), WireJson::Nat(le as u64));
                    }
                    facts.push(WireJson::Obj(map));
                }
            }
        }
    }

    (facts, total > MAX_EVIDENCE_FACTS, total)
}

/// `EvidenceDoc.inputs` に `observed_facts` が未設定なら補完する。
pub fn inject_observed_facts_into_inputs(ir: &UnifiedIr, mut inputs_doc: WireJson) -> WireJson {
    let (facts, truncated, total) = {
        let WireJson::Obj(ref map) = inputs_doc else {
            return inputs_doc;
        };
        if map.contains_key("observed_facts") {
            return inputs_doc;
        }
        collect_observed_facts_for_inputs(ir, &inputs_doc)
    };
    if let WireJson::Obj(ref mut map) = inputs_doc {
        map.insert("observed_facts".to_owned(), WireJson::Arr(facts));
        if truncated {
            map.insert("observed_facts_truncated".to_owned(), WireJson::Bool(true));
            map.insert(
                "observed_facts_total".to_owned(),
                WireJson::Nat(total as u64),
            );
        }
    }
    inputs_doc
}

/// `applicability_checks` が空のとき、スコープ・使用バックエンドに基づく 1 件のチェック記録を補完する。
pub fn default_scope_applicability_checks(
    checks: Vec<ApplicabilityCheck>,
    scope_kind: ProofScopeKind,
    backends_used: &[BackendKind],
    applicability_satisfied: bool,
) -> Vec<ApplicabilityCheck> {
    if !checks.is_empty() {
        return checks;
    }
    let backends_csv: Vec<&str> = backends_used.iter().map(|b| b.as_str()).collect();
    vec![ApplicabilityCheck {
        name: "scope_applicability".to_owned(),
        passed: applicability_satisfied,
        detail: format!("{} ({})", scope_kind.as_str(), backends_csv.join(", ")),
    }]
}

/// 全 38 種 `BackendKind` に対する選択理由の説明文を返す。
pub fn backend_reason(backend: BackendKind) -> &'static str {
    match backend {
        BackendKind::BasicEval => "スナップショット既知値上の基底環境で不変条件・view を直接評価",
        BackendKind::Partial => "欠測値を含む入力に対し三値論理および超評価で厳密下界を判定",
        BackendKind::SafeScheme => {
            "スキーム全語安全性（affine 安定化判定・非可換反例語探索）を適用"
        }
        BackendKind::OpenRepair => "公開境界固定・線形閉部分観測下の修復不能性を判定",
        BackendKind::FiniteRepair => "有限探索領域上の修復割当を全数評価して最小コスト解を探索",
        BackendKind::Snf => "Smith 標準形 (SNF) を用いて整数・有理数の線形制約系を厳密求解",
        BackendKind::RationalHalfspace => {
            "有理数線形等式と半空間制約を Fourier-Motzkin / Farkas 証明付きで求解"
        }
        BackendKind::ShigureSolve => {
            "多項式・理想基底 (Gröbner / Rabinowitsch) による厳密代数修復探索を実行"
        }
        BackendKind::Preservation => "設計不変条件・保存則の保存性を代数核へ変換して検証",
        BackendKind::Interaction => "不成立制約群から極小相互作用部分族 (MUS / 座標面支持) を抽出",
        BackendKind::IntegerObstruction => {
            "素数冪剰余上の局所障害および周期上界により整数非可解性を証明"
        }
        BackendKind::Lift => "平方零拡大・syzygy 持ち上げ障害を計算して高次線形化不能性を診断",
        BackendKind::Artin => "普遍 Artin 試験で非線形障害が顕在化する最小次数を検出",
        BackendKind::RepairObs => "観測コスト・修復スコープ・パレート前線の多目的最適化を実行",
        BackendKind::MultiLift => {
            "将来要求スカラーパラメータに対する一次持ち上げ障害・接空間欠損を解析"
        }
        BackendKind::Assemble => {
            "複数担当スナップショットの共有キー結合と操作自然性・全体 Law を統合検証"
        }
        BackendKind::AssembleMap => "担当間対応写像に基づき ArchMap スナップショットを整合合成",
        BackendKind::Localize => "並列 PR 変更の局所影響範囲と重なり領域を切り分け",
        BackendKind::Diagnose => "複数変更合流時の衝突・非整合要因を厳密診断",
        BackendKind::Diagram => "図式可換性および多段合成の保存性を代数的・記号的に検証",
        BackendKind::Visibility => "公開境界からの局所可視性・偽一致反例・最小追加公開項目を算出",
        BackendKind::Path => "段階移行パス上の状態遷移妥当性と実行経路を検証",
        BackendKind::Transfer => "位相・表現変換間での状態移送と不変量保存を検証",
        BackendKind::MigrationPlan => "段階移行計画（同時変更幅・最小橋）を探索・検算",
        BackendKind::TreeGroupoid => "位相的木・亜群構造上の段階移行整合性を検証",
        BackendKind::Diagnostics => "粗／細読み解像度比較または多段診断の整合性を解析",
        BackendKind::Atlas => "パラメータ空間のアトラス被覆・局所チャート存在性を解析",
        BackendKind::Multisource => "複数情報源間の競合候補・支持根拠・MUS をトリアージ",
        BackendKind::Occurrence => "別名候補・出現文脈同値性（分離コンテキスト探索）を検証",
        BackendKind::Needed => "未決ハンドルを確定させる最小追加観測スロット群を同定",
        BackendKind::Observe => "観測計画に基づく欠測補完と識別能力を評価",
        BackendKind::Robustness => "解釈分岐族に対する頑健性（普遍性・指定候補・全環判定）を検証",
        BackendKind::Chevalley => "解釈分岐上の構成可能集合像・Chevalley 射影を厳密計算",
        BackendKind::Observations => "解釈分岐分離のための観測選択・適応決定木を計算",
        BackendKind::HankelRealization => {
            "入出力トレースの Hankel 行列から最小線形実現と分離語を導出"
        }
        BackendKind::CheckFibers => "公開境界から見た観測ファイバー分離・隠れた差異の有無を検査",
        BackendKind::Revision => "前後スナップショット比較における無効化錐・SNF 再利用・退行を解析",
        BackendKind::TlaBridge => "有限範囲の TLA+ 仕様導出または TLC 実行ログの厳密還流を実行",
    }
}

/// `certificates` マップの各エントリを 1 行要約文字列マップへ変換する。
pub fn summarize_certificates(certs: &BTreeMap<String, WireJson>) -> WireJson {
    let mut out = WireJsonObject::new();
    for (name, val) in certs {
        let summary = match val {
            WireJson::Obj(o) => {
                let keys: Vec<&str> = o.keys().take(6).map(String::as_str).collect();
                if o.len() > 6 {
                    format!("object({} keys: {}, ...)", o.len(), keys.join(", "))
                } else {
                    format!("object({} keys: {})", o.len(), keys.join(", "))
                }
            }
            WireJson::Arr(a) => format!("array(len={})", a.len()),
            WireJson::Str(s) => format!("string(len={})", s.len()),
            WireJson::Bool(b) => format!("bool({b})"),
            WireJson::Nat(n) => format!("nat({n})"),
            WireJson::Int(n) => format!("int({n})"),
            WireJson::NodeReferences(refs) => format!("node_refs(len={})", refs.len()),
            WireJson::Null => "null".to_owned(),
        };
        out.insert(name.clone(), WireJson::Str(summary));
    }
    WireJson::Obj(out)
}
