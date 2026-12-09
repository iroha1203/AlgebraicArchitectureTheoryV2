//! `EvidenceDoc` 補完・`archsig explain` 用の依存観測事実（欠測・切り捨て明示付き）抽出とバックエンド理由記述。

use crate::classify::collect_typed_expr_refs;
use crate::codes::BackendKind;
use crate::envelope::ResponseEnvelope;
use crate::ir_digest::format_ir_value;
use crate::json_wire::{WireJson, WireJsonObject};
use crate::model::{FieldState, UnifiedIr};
use crate::provenance::ProvenanceRef;
use crate::typed::{IrChangeClause, TypedExpr};
use archsig_lang::ast::law::InvariantRole;
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_EVIDENCE_FACTS: usize = 256;

/// `EvidenceDoc.inputs` および `archsig explain` へ記録する観測・欠測事実バンドル。
#[derive(Clone, Debug)]
pub struct ObservedFactsBundle {
    pub facts: Vec<WireJson>,
    pub truncated: bool,
    pub total: usize,
    pub omitted: usize,
    pub missing_count: usize,
    pub scope: &'static str,
}

#[derive(Default)]
struct DepFilter {
    explicit_slots: BTreeSet<(String, String)>,
    type_fields: BTreeSet<(String, String)>,
    subjects: BTreeSet<String>,
}

impl DepFilter {
    fn is_scoped(&self) -> bool {
        !self.explicit_slots.is_empty() || !self.type_fields.is_empty() || !self.subjects.is_empty()
    }
}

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

fn add_expr_type_fields(
    ir: &UnifiedIr,
    expr: &TypedExpr,
    out: &mut BTreeSet<(String, String)>,
    visited_views: &mut BTreeSet<String>,
) {
    let refs = collect_typed_expr_refs(expr);
    out.extend(refs.type_fields);
    for vq in refs.view_qnames {
        if visited_views.insert(vq.clone())
            && let Some(view) = ir.visibility_cover.views.get(&vq)
        {
            add_expr_type_fields(ir, &view.body, out, visited_views);
        }
    }
}

fn add_invariant_deps(
    ir: &UnifiedIr,
    inv_qname: &str,
    filter: &mut DepFilter,
    visited_views: &mut BTreeSet<String>,
) {
    if let Some(inv) = ir.constraint_system.invariants.get(inv_qname) {
        filter
            .type_fields
            .extend(inv.support_fields.iter().cloned());
        if let Some(w) = &inv.when_expr {
            add_expr_type_fields(ir, w, &mut filter.type_fields, visited_views);
        }
        add_expr_type_fields(ir, &inv.body, &mut filter.type_fields, visited_views);
    }
}

fn parse_slot_pair(raw: &str) -> Option<(String, String)> {
    let lhs = raw.split('=').next().unwrap_or(raw).trim();
    let without_snap = if let Some(rest) = lhs.strip_prefix('@') {
        rest.split_once('/').map(|(_, r)| r).unwrap_or(lhs)
    } else {
        lhs
    };
    let (subj, field) = without_snap.split_once('.')?;
    if subj.is_empty() || field.is_empty() {
        return None;
    }
    Some((subj.trim().to_owned(), field.trim().to_owned()))
}

fn build_dependency_filter(
    ir: &UnifiedIr,
    inputs: &WireJson,
    envelope: Option<&ResponseEnvelope>,
) -> DepFilter {
    let mut filter = DepFilter::default();
    let mut visited_views = BTreeSet::new();

    if let WireJson::Obj(map) = inputs {
        if let Some(WireJson::Str(subj)) = map.get("subject") {
            filter.subjects.insert(subj.clone());
        }
        if let Some(WireJson::Arr(wn)) = map.get("why_not") {
            for item in wn {
                if let WireJson::Str(s) = item
                    && let Some(pair) = parse_slot_pair(s)
                {
                    filter.explicit_slots.insert(pair);
                }
            }
        }
        if let Some(WireJson::Str(ch_qname)) = map.get("change")
            && let Some(ch) = ir.change_model.changes.get(ch_qname)
        {
            filter.type_fields.extend(ch.fixed_fields.iter().cloned());
            filter.type_fields.extend(ch.target_fields.iter().cloned());
            filter
                .type_fields
                .extend(ch.observe_cost_fields.iter().cloned());
            for vq in &ch.referenced_views {
                if visited_views.insert(vq.clone())
                    && let Some(view) = ir.visibility_cover.views.get(vq)
                {
                    add_expr_type_fields(
                        ir,
                        &view.body,
                        &mut filter.type_fields,
                        &mut visited_views,
                    );
                }
            }
            if let Some(w) = &ch.when_expr {
                add_expr_type_fields(ir, w, &mut filter.type_fields, &mut visited_views);
            }
            for e in &ch.goal_exprs {
                add_expr_type_fields(ir, e, &mut filter.type_fields, &mut visited_views);
            }
            for e in &ch.invertible_exprs {
                add_expr_type_fields(ir, e, &mut filter.type_fields, &mut visited_views);
            }
            for cl in &ch.clauses {
                if let IrChangeClause::Allow { value, .. } = cl {
                    add_expr_type_fields(ir, value, &mut filter.type_fields, &mut visited_views);
                }
            }
            for (qname, inv) in &ir.constraint_system.invariants {
                if inv.role == InvariantRole::Required {
                    add_invariant_deps(ir, qname, &mut filter, &mut visited_views);
                }
            }
        }
        for key in ["target", "targets"] {
            if let Some(v) = map.get(key) {
                match v {
                    WireJson::Str(t) => {
                        add_invariant_deps(ir, t, &mut filter, &mut visited_views);
                    }
                    WireJson::Arr(items) => {
                        for item in items {
                            if let WireJson::Str(t) = item {
                                add_invariant_deps(ir, t, &mut filter, &mut visited_views);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    if let Some(env) = envelope {
        for m in &env.missing_slots {
            filter
                .explicit_slots
                .insert((m.subject.clone(), m.field.clone()));
        }
        for f in &env.findings {
            if let WireJson::Obj(d) = &f.detail {
                if let Some(WireJson::Str(inv_q)) = d.get("invariant") {
                    add_invariant_deps(ir, inv_q, &mut filter, &mut visited_views);
                }
                if let (Some(WireJson::Str(s)), Some(WireJson::Str(fld))) =
                    (d.get("subject"), d.get("field"))
                {
                    filter.explicit_slots.insert((s.clone(), fld.clone()));
                }
                if let Some(WireJson::Obj(bindings)) = d.get("bindings") {
                    for v in bindings.values() {
                        if let WireJson::Str(s) = v {
                            filter.subjects.insert(s.clone());
                        }
                    }
                }
                for key in ["missing_slots", "pinned_unspecified_slots"] {
                    if let Some(WireJson::Arr(arr)) = d.get(key) {
                        for item in arr {
                            if let WireJson::Str(s) = item
                                && let Some(pair) = parse_slot_pair(s)
                            {
                                filter.explicit_slots.insert(pair);
                            }
                        }
                    }
                }
            }
        }
        for cand in &env.candidates {
            if let WireJson::Obj(p) = &cand.payload {
                if let Some(WireJson::Arr(assigns)) = p.get("assignments") {
                    for a in assigns {
                        if let WireJson::Obj(ao) = a
                            && let (Some(WireJson::Str(s)), Some(WireJson::Str(fld))) =
                                (ao.get("subject"), ao.get("field"))
                        {
                            filter.explicit_slots.insert((s.clone(), fld.clone()));
                        }
                    }
                }
                if let Some(WireJson::Arr(scope)) = p.get("scope") {
                    for item in scope {
                        if let WireJson::Str(s) = item
                            && let Some(pair) = parse_slot_pair(s)
                        {
                            filter.explicit_slots.insert(pair);
                        }
                    }
                }
            }
        }
        if env.command == "verify" && filter.type_fields.is_empty() {
            for (qname, inv) in &ir.constraint_system.invariants {
                if inv.role == InvariantRole::Required {
                    add_invariant_deps(ir, qname, &mut filter, &mut visited_views);
                }
            }
        }
    }

    filter
}

fn push_provenance_fields(map: &mut WireJsonObject, prov: &ProvenanceRef) {
    map.insert(
        "origin_id".to_owned(),
        WireJson::Str(prov.origin_id.clone()),
    );
    map.insert(
        "origin_mode".to_owned(),
        WireJson::Str(prov.origin_mode.as_str().to_owned()),
    );
    map.insert(
        "origin_kind".to_owned(),
        WireJson::Str(prov.origin_kind.as_str().to_owned()),
    );
    if let Some(p) = &prov.anchor_path {
        map.insert("path".to_owned(), WireJson::Str(p.clone()));
    }
    if let Some(ls) = prov.line_start {
        map.insert("line_start".to_owned(), WireJson::Nat(ls as u64));
    }
    if let Some(le) = prov.line_end {
        map.insert("line_end".to_owned(), WireJson::Nat(le as u64));
    }
}

fn build_fact_wire(
    snap_id: &str,
    subj_id: &str,
    field_name: &str,
    state: &FieldState,
    subj_prov: &ProvenanceRef,
) -> (WireJson, bool) {
    let mut map = WireJsonObject::new();
    map.insert("snapshot".to_owned(), WireJson::Str(snap_id.to_owned()));
    map.insert("subject".to_owned(), WireJson::Str(subj_id.to_owned()));
    map.insert("field".to_owned(), WireJson::Str(field_name.to_owned()));
    match state {
        FieldState::Known {
            value, provenance, ..
        } => {
            map.insert("state".to_owned(), WireJson::Str("observed".to_owned()));
            map.insert("value".to_owned(), WireJson::Str(format_ir_value(value)));
            push_provenance_fields(&mut map, provenance);
            (WireJson::Obj(map), false)
        }
        FieldState::Missing { ty } => {
            map.insert("state".to_owned(), WireJson::Str("missing".to_owned()));
            map.insert("value".to_owned(), WireJson::Str("missing".to_owned()));
            map.insert(
                "field_type".to_owned(),
                WireJson::Str(archsig_lang::digest::format_resolved_type(ty)),
            );
            push_provenance_fields(&mut map, subj_prov);
            (WireJson::Obj(map), true)
        }
    }
}

/// 計算の依存スロット（既知値・欠測値の両方）を優先抽出し、上限・切り捨て情報つきで返す。
pub fn collect_observed_facts_for_context(
    ir: &UnifiedIr,
    inputs: &WireJson,
    envelope: Option<&ResponseEnvelope>,
) -> ObservedFactsBundle {
    let snapshots = collect_target_snapshots(ir, inputs);
    let filter = build_dependency_filter(ir, inputs, envelope);
    let is_scoped = filter.is_scoped();

    let mut priority_entries: Vec<(u8, WireJson, bool)> = Vec::new();
    for snap_id in &snapshots {
        let Some(snap) = ir.object_model.snapshots.get(snap_id) else {
            continue;
        };
        for (subj_id, subj) in &snap.subjects {
            for (field_name, state) in &subj.fields {
                let slot_key = (subj_id.clone(), field_name.clone());
                let is_explicit = filter.explicit_slots.contains(&slot_key);
                let is_type_field = filter
                    .type_fields
                    .contains(&(subj.type_qname.clone(), field_name.clone()));
                let is_subject_match =
                    filter.type_fields.is_empty() && filter.subjects.contains(subj_id);
                if is_scoped && !is_explicit && !is_type_field && !is_subject_match {
                    continue;
                }
                let (wire, is_missing) =
                    build_fact_wire(snap_id, subj_id, field_name, state, &subj.provenance);
                let tier = match (is_explicit, is_missing) {
                    (true, true) => 0,
                    (true, false) => 1,
                    (false, true) => 2,
                    (false, false) => 3,
                };
                priority_entries.push((tier, wire, is_missing));
            }
        }
    }

    priority_entries.sort_by_key(|(tier, _, _)| *tier);
    let total = priority_entries.len();
    let missing_count = priority_entries.iter().filter(|(_, _, m)| *m).count();
    let facts: Vec<WireJson> = priority_entries
        .into_iter()
        .take(MAX_EVIDENCE_FACTS)
        .map(|(_, w, _)| w)
        .collect();
    let truncated = total > facts.len();
    let omitted = total.saturating_sub(facts.len());

    ObservedFactsBundle {
        facts,
        truncated,
        total,
        omitted,
        missing_count,
        scope: if is_scoped {
            "dependency_scoped"
        } else {
            "snapshot_wide"
        },
    }
}

/// 後方互換ラッパ（`ResponseEnvelope` なしでの収集）。
pub fn collect_observed_facts_for_inputs(
    ir: &UnifiedIr,
    inputs: &WireJson,
) -> (Vec<WireJson>, bool, usize) {
    let b = collect_observed_facts_for_context(ir, inputs, None);
    (b.facts, b.truncated, b.total)
}

/// `EvidenceDoc.inputs` に `observed_facts` および切り捨て・欠測メタ情報を補完する。
pub fn inject_observed_facts_into_inputs(ir: &UnifiedIr, inputs_doc: WireJson) -> WireJson {
    inject_observed_facts_for_envelope(ir, inputs_doc, None)
}

/// `ResponseEnvelope` の依存情報を用いて `EvidenceDoc.inputs` に観測・欠測事実を補完する。
pub fn inject_observed_facts_for_envelope(
    ir: &UnifiedIr,
    mut inputs_doc: WireJson,
    envelope: Option<&ResponseEnvelope>,
) -> WireJson {
    let bundle = {
        let WireJson::Obj(ref map) = inputs_doc else {
            return inputs_doc;
        };
        if map.contains_key("observed_facts") {
            return inputs_doc;
        }
        collect_observed_facts_for_context(ir, &inputs_doc, envelope)
    };
    if let WireJson::Obj(ref mut map) = inputs_doc {
        map.insert("observed_facts".to_owned(), WireJson::Arr(bundle.facts));
        map.insert(
            "observed_facts_total".to_owned(),
            WireJson::Nat(bundle.total as u64),
        );
        map.insert(
            "observed_facts_truncated".to_owned(),
            WireJson::Bool(bundle.truncated),
        );
        map.insert(
            "observed_facts_omitted".to_owned(),
            WireJson::Nat(bundle.omitted as u64),
        );
        map.insert(
            "observed_facts_missing_count".to_owned(),
            WireJson::Nat(bundle.missing_count as u64),
        );
        map.insert(
            "observed_facts_scope".to_owned(),
            WireJson::Str(bundle.scope.to_owned()),
        );
    }
    inputs_doc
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
        BackendKind::Revision => "前後スナップショット比較における影響範囲・SNF 再利用・退行を解析",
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
