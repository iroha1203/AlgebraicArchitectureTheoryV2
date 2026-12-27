//! 統一出力封筒（`archsig.response/1`）および監査証跡（`evidence.json`）（`results.md §1–§3`）。

use crate::codes::{
    BackendKind, FindingKind, HumanGate, InterruptKind, ProofScopeKind, Severity, SourceFreshness,
    UndeterminedCode, Verdict, resolve_exit_code,
};
use crate::error::{IrError, IrResult};
use crate::finding_codes::FindingCode;
use crate::json_wire::{
    WireJson, WireJsonExt, opt_str_field, opt_u64_field, parse_wire_json, req_field,
};
use crate::provenance::SourceLocation;
use std::collections::BTreeMap;

pub const RESPONSE_FORMAT: &str = "archsig.response/1";
pub const RESPONSE_SEMANTICS: &str = "archsig/0.6.0";

/// `findings[]` 要素（`results.md §2.3`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finding {
    pub id: String,
    pub kind: FindingKind,
    pub severity: Severity,
    pub code: FindingCode,
    pub title: String,
    pub detail: WireJson,
    pub locations: Vec<SourceLocation>,
}

impl Finding {
    pub fn to_wire_json(&self) -> WireJson {
        WireJson::obj([
            ("id", WireJson::Str(self.id.clone())),
            ("kind", WireJson::Str(self.kind.as_str().to_owned())),
            ("severity", WireJson::Str(self.severity.as_str().to_owned())),
            ("code", WireJson::Str(self.code.as_str().to_owned())),
            ("title", WireJson::Str(self.title.clone())),
            ("detail", self.detail.clone()),
            (
                "locations",
                WireJson::Arr(
                    self.locations
                        .iter()
                        .map(SourceLocation::to_wire_json)
                        .collect(),
                ),
            ),
        ])
    }

    pub fn from_wire_json(v: &WireJson) -> IrResult<Self> {
        let obj = v.as_obj("Finding")?;
        let id = req_field(obj, "id", "Finding")?
            .as_str("Finding.id")?
            .to_owned();
        let kind_s = req_field(obj, "kind", "Finding")?.as_str("Finding.kind")?;
        let kind = FindingKind::parse(kind_s)
            .ok_or_else(|| IrError::invalid_envelope(format!("unknown finding kind `{kind_s}`")))?;
        let sev_s = req_field(obj, "severity", "Finding")?.as_str("Finding.severity")?;
        let severity = Severity::parse(sev_s).ok_or_else(|| {
            IrError::invalid_envelope(format!("unknown finding severity `{sev_s}`"))
        })?;
        let code_s = req_field(obj, "code", "Finding")?.as_str("Finding.code")?;
        let code = FindingCode::parse(code_s)
            .ok_or_else(|| IrError::invalid_envelope(format!("unknown finding code `{code_s}`")))?;
        let title = req_field(obj, "title", "Finding")?
            .as_str("Finding.title")?
            .to_owned();
        let detail = req_field(obj, "detail", "Finding")?.clone();
        let _ = detail.as_obj("Finding.detail")?;
        let locs_raw = req_field(obj, "locations", "Finding")?.as_arr("Finding.locations")?;
        let mut locations = Vec::with_capacity(locs_raw.len());
        for loc in locs_raw {
            locations.push(SourceLocation::from_wire_json(loc)?);
        }
        Ok(Self {
            id,
            kind,
            severity,
            code,
            title,
            detail,
            locations,
        })
    }
}

/// 複数解・複数観測計画における連番候補（`<handle>#<index>` 参照先、`results.md §2.2`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CandidateEntry {
    pub index: usize,
    pub kind: String,
    pub label: String,
    pub cost: Option<String>,
    pub payload: WireJson,
}

impl CandidateEntry {
    pub fn to_wire_json(&self) -> WireJson {
        WireJson::obj([
            ("index", WireJson::Nat(self.index as u64)),
            ("kind", WireJson::Str(self.kind.clone())),
            ("label", WireJson::Str(self.label.clone())),
            (
                "cost",
                self.cost
                    .as_ref()
                    .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
            ),
            ("payload", self.payload.clone()),
        ])
    }

    pub fn from_wire_json(v: &WireJson) -> IrResult<Self> {
        let obj = v.as_obj("CandidateEntry")?;
        Ok(Self {
            index: req_field(obj, "index", "CandidateEntry")?.as_usize("CandidateEntry.index")?,
            kind: req_field(obj, "kind", "CandidateEntry")?
                .as_str("CandidateEntry.kind")?
                .to_owned(),
            label: req_field(obj, "label", "CandidateEntry")?
                .as_str("CandidateEntry.label")?
                .to_owned(),
            cost: opt_str_field(obj, "cost", "CandidateEntry")?,
            payload: req_field(obj, "payload", "CandidateEntry")?.clone(),
        })
    }
}

/// `missing_slots[]` 要素。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MissingSlot {
    pub snapshot: String,
    pub subject: String,
    pub field: String,
    pub field_type: String,
    pub suggested_locations: Vec<SourceLocation>,
}

impl MissingSlot {
    pub fn to_wire_json(&self) -> WireJson {
        WireJson::obj([
            ("snapshot", WireJson::Str(self.snapshot.clone())),
            ("subject", WireJson::Str(self.subject.clone())),
            ("field", WireJson::Str(self.field.clone())),
            ("field_type", WireJson::Str(self.field_type.clone())),
            (
                "suggested_locations",
                WireJson::Arr(
                    self.suggested_locations
                        .iter()
                        .map(SourceLocation::to_wire_json)
                        .collect(),
                ),
            ),
        ])
    }

    pub fn from_wire_json(v: &WireJson) -> IrResult<Self> {
        let obj = v.as_obj("MissingSlot")?;
        let locs_raw =
            req_field(obj, "suggested_locations", "MissingSlot")?.as_arr("MissingSlot.locs")?;
        let mut suggested_locations = Vec::with_capacity(locs_raw.len());
        for loc in locs_raw {
            suggested_locations.push(SourceLocation::from_wire_json(loc)?);
        }
        Ok(Self {
            snapshot: req_field(obj, "snapshot", "MissingSlot")?
                .as_str("MissingSlot.snapshot")?
                .to_owned(),
            subject: req_field(obj, "subject", "MissingSlot")?
                .as_str("MissingSlot.subject")?
                .to_owned(),
            field: req_field(obj, "field", "MissingSlot")?
                .as_str("MissingSlot.field")?
                .to_owned(),
            field_type: req_field(obj, "field_type", "MissingSlot")?
                .as_str("MissingSlot.field_type")?
                .to_owned(),
            suggested_locations,
        })
    }
}

/// AI 自律ループ用 `next_actions[]`（`results.md §2.4`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NextAction {
    RunCommand {
        command: String,
        reason: String,
    },
    RecordObservation {
        snapshot: String,
        subject: String,
        field: String,
        suggested_locations: Vec<SourceLocation>,
        reason: String,
    },
    RunTla {
        command: String,
        reason: String,
    },
    AdjustLimit {
        limit_name: String,
        current: u64,
        observed: u64,
        command: String,
    },
    AskHuman {
        gate: HumanGate,
        options: Vec<String>,
        reason: String,
    },
}

impl NextAction {
    pub fn to_wire_json(&self) -> WireJson {
        match self {
            Self::RunCommand { command, reason } => WireJson::obj([
                ("action", WireJson::Str("run_command".to_owned())),
                ("command", WireJson::Str(command.clone())),
                ("reason", WireJson::Str(reason.clone())),
            ]),
            Self::RecordObservation {
                snapshot,
                subject,
                field,
                suggested_locations,
                reason,
            } => WireJson::obj([
                ("action", WireJson::Str("record_observation".to_owned())),
                ("snapshot", WireJson::Str(snapshot.clone())),
                ("subject", WireJson::Str(subject.clone())),
                ("field", WireJson::Str(field.clone())),
                (
                    "suggested_locations",
                    WireJson::Arr(
                        suggested_locations
                            .iter()
                            .map(SourceLocation::to_wire_json)
                            .collect(),
                    ),
                ),
                ("reason", WireJson::Str(reason.clone())),
            ]),
            Self::RunTla { command, reason } => WireJson::obj([
                ("action", WireJson::Str("run_tla".to_owned())),
                ("command", WireJson::Str(command.clone())),
                ("reason", WireJson::Str(reason.clone())),
            ]),
            Self::AdjustLimit {
                limit_name,
                current,
                observed,
                command,
            } => WireJson::obj([
                ("action", WireJson::Str("adjust_limit".to_owned())),
                ("limit_name", WireJson::Str(limit_name.clone())),
                ("current", WireJson::Nat(*current)),
                ("observed", WireJson::Nat(*observed)),
                ("command", WireJson::Str(command.clone())),
            ]),
            Self::AskHuman {
                gate,
                options,
                reason,
            } => WireJson::obj([
                ("action", WireJson::Str("ask_human".to_owned())),
                ("gate", WireJson::Str(gate.as_str().to_owned())),
                (
                    "options",
                    WireJson::Arr(options.iter().cloned().map(WireJson::Str).collect()),
                ),
                ("reason", WireJson::Str(reason.clone())),
            ]),
        }
    }

    pub fn from_wire_json(v: &WireJson) -> IrResult<Self> {
        let obj = v.as_obj("NextAction")?;
        let action = req_field(obj, "action", "NextAction")?.as_str("NextAction.action")?;
        match action {
            "run_command" => Ok(Self::RunCommand {
                command: req_field(obj, "command", "NextAction")?
                    .as_str("NextAction.command")?
                    .to_owned(),
                reason: req_field(obj, "reason", "NextAction")?
                    .as_str("NextAction.reason")?
                    .to_owned(),
            }),
            "record_observation" => {
                let locs_raw = req_field(obj, "suggested_locations", "NextAction")?
                    .as_arr("NextAction.suggested_locations")?;
                let mut suggested_locations = Vec::with_capacity(locs_raw.len());
                for loc in locs_raw {
                    suggested_locations.push(SourceLocation::from_wire_json(loc)?);
                }
                Ok(Self::RecordObservation {
                    snapshot: req_field(obj, "snapshot", "NextAction")?
                        .as_str("NextAction.snapshot")?
                        .to_owned(),
                    subject: req_field(obj, "subject", "NextAction")?
                        .as_str("NextAction.subject")?
                        .to_owned(),
                    field: req_field(obj, "field", "NextAction")?
                        .as_str("NextAction.field")?
                        .to_owned(),
                    suggested_locations,
                    reason: req_field(obj, "reason", "NextAction")?
                        .as_str("NextAction.reason")?
                        .to_owned(),
                })
            }
            "run_tla" => Ok(Self::RunTla {
                command: req_field(obj, "command", "NextAction")?
                    .as_str("NextAction.command")?
                    .to_owned(),
                reason: req_field(obj, "reason", "NextAction")?
                    .as_str("NextAction.reason")?
                    .to_owned(),
            }),
            "adjust_limit" => Ok(Self::AdjustLimit {
                limit_name: req_field(obj, "limit_name", "NextAction")?
                    .as_str("NextAction.limit_name")?
                    .to_owned(),
                current: req_field(obj, "current", "NextAction")?.as_u64("NextAction.current")?,
                observed: req_field(obj, "observed", "NextAction")?
                    .as_u64("NextAction.observed")?,
                command: req_field(obj, "command", "NextAction")?
                    .as_str("NextAction.command")?
                    .to_owned(),
            }),
            "ask_human" => {
                let gate_s = req_field(obj, "gate", "NextAction")?.as_str("NextAction.gate")?;
                let gate = HumanGate::parse(gate_s)
                    .ok_or_else(|| IrError::invalid_envelope(format!("unknown gate `{gate_s}`")))?;
                let opts = match obj.get("options") {
                    Some(arr) => arr
                        .as_arr("NextAction.options")?
                        .iter()
                        .map(|o| o.as_str("NextAction.option").map(str::to_owned))
                        .collect::<IrResult<Vec<_>>>()?,
                    None => Vec::new(),
                };
                Ok(Self::AskHuman {
                    gate,
                    options: opts,
                    reason: req_field(obj, "reason", "NextAction")?
                        .as_str("NextAction.reason")?
                        .to_owned(),
                })
            }
            other => Err(IrError::invalid_envelope(format!(
                "unknown next_action `{other}`"
            ))),
        }
    }
}

/// 結論の成立条件・範囲（`results.md §2.5`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofScope {
    pub scope_kind: ProofScopeKind,
    pub backends_used: Vec<BackendKind>,
    pub source_freshness: SourceFreshness,
    pub applicability_satisfied: bool,
    pub bounded: bool,
    pub vacuously_true_empty_fiber: bool,
    pub reevaluation_verified: bool,
    pub caveat: String,
}

impl ProofScope {
    pub fn to_wire_json(&self) -> WireJson {
        WireJson::obj([
            (
                "scope_kind",
                WireJson::Str(self.scope_kind.as_str().to_owned()),
            ),
            (
                "backends_used",
                WireJson::Arr(
                    self.backends_used
                        .iter()
                        .map(|b| WireJson::Str(b.as_str().to_owned()))
                        .collect(),
                ),
            ),
            (
                "source_freshness",
                WireJson::Str(self.source_freshness.as_str().to_owned()),
            ),
            (
                "applicability_satisfied",
                WireJson::Bool(self.applicability_satisfied),
            ),
            ("bounded", WireJson::Bool(self.bounded)),
            (
                "vacuously_true_empty_fiber",
                WireJson::Bool(self.vacuously_true_empty_fiber),
            ),
            (
                "reevaluation_verified",
                WireJson::Bool(self.reevaluation_verified),
            ),
            ("caveat", WireJson::Str(self.caveat.clone())),
        ])
    }

    pub fn from_wire_json(v: &WireJson) -> IrResult<Self> {
        let obj = v.as_obj("ProofScope")?;
        let sk_s = req_field(obj, "scope_kind", "ProofScope")?.as_str("ProofScope.scope_kind")?;
        let scope_kind = ProofScopeKind::parse(sk_s)
            .ok_or_else(|| IrError::invalid_envelope(format!("unknown scope_kind `{sk_s}`")))?;
        let bu_raw =
            req_field(obj, "backends_used", "ProofScope")?.as_arr("ProofScope.backends_used")?;
        let mut backends_used = Vec::with_capacity(bu_raw.len());
        for b in bu_raw {
            let bs = b.as_str("ProofScope.backend")?;
            let bk = BackendKind::parse(bs)
                .ok_or_else(|| IrError::invalid_envelope(format!("unknown backend_kind `{bs}`")))?;
            backends_used.push(bk);
        }
        let sf_s = req_field(obj, "source_freshness", "ProofScope")?
            .as_str("ProofScope.source_freshness")?;
        let source_freshness = SourceFreshness::parse(sf_s).ok_or_else(|| {
            IrError::invalid_envelope(format!("unknown source_freshness `{sf_s}`"))
        })?;
        Ok(Self {
            scope_kind,
            backends_used,
            source_freshness,
            applicability_satisfied: req_field(obj, "applicability_satisfied", "ProofScope")?
                .as_bool("ProofScope.applicability_satisfied")?,
            bounded: req_field(obj, "bounded", "ProofScope")?.as_bool("ProofScope.bounded")?,
            vacuously_true_empty_fiber: req_field(obj, "vacuously_true_empty_fiber", "ProofScope")?
                .as_bool("ProofScope.vacuously_true_empty_fiber")?,
            reevaluation_verified: req_field(obj, "reevaluation_verified", "ProofScope")?
                .as_bool("ProofScope.reevaluation_verified")?,
            caveat: req_field(obj, "caveat", "ProofScope")?
                .as_str("ProofScope.caveat")?
                .to_owned(),
        })
    }
}

/// 入力・構成エラー用の `issues[]` 要素。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IssueItem {
    pub code: String,
    pub message: String,
    pub path: Option<String>,
    pub line: Option<u64>,
    pub col: Option<u64>,
}

impl IssueItem {
    pub fn to_wire_json(&self) -> WireJson {
        WireJson::obj([
            ("code", WireJson::Str(self.code.clone())),
            ("message", WireJson::Str(self.message.clone())),
            (
                "path",
                self.path
                    .as_ref()
                    .map_or(WireJson::Null, |p| WireJson::Str(p.clone())),
            ),
            ("line", self.line.map_or(WireJson::Null, WireJson::Nat)),
            ("col", self.col.map_or(WireJson::Null, WireJson::Nat)),
        ])
    }

    pub fn from_wire_json(v: &WireJson) -> IrResult<Self> {
        let obj = v.as_obj("IssueItem")?;
        Ok(Self {
            code: req_field(obj, "code", "IssueItem")?
                .as_str("IssueItem.code")?
                .to_owned(),
            message: req_field(obj, "message", "IssueItem")?
                .as_str("IssueItem.message")?
                .to_owned(),
            path: opt_str_field(obj, "path", "IssueItem")?,
            line: opt_u64_field(obj, "line", "IssueItem")?,
            col: opt_u64_field(obj, "col", "IssueItem")?,
        })
    }
}

/// 統一出力封筒（`archsig.response/1`、`results.md §1–§2`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResponseEnvelope {
    pub format: String,
    pub semantics: String,
    pub command: String,
    pub verdict: Verdict,
    pub exit_code: u8,
    pub interrupt_kind: Option<InterruptKind>,
    pub handle: Option<String>,
    pub summary: String,
    pub findings: Vec<Finding>,
    pub candidates: Vec<CandidateEntry>,
    pub missing_slots: Vec<MissingSlot>,
    pub next_actions: Vec<NextAction>,
    pub proof_scope: Option<ProofScope>,
    pub evidence_ref: Option<String>,
    pub issues: Vec<IssueItem>,
}

impl ResponseEnvelope {
    /// 非計算コマンド・事前エラー用の共通基本構築（`format`/`semantics`/`exit_code` を規約固定）。
    pub fn noncompute(
        command: impl Into<String>,
        verdict: Verdict,
        summary: impl Into<String>,
        findings: Vec<Finding>,
        missing_slots: Vec<MissingSlot>,
        next_actions: Vec<NextAction>,
    ) -> Self {
        Self {
            format: RESPONSE_FORMAT.to_owned(),
            semantics: RESPONSE_SEMANTICS.to_owned(),
            command: command.into(),
            verdict,
            exit_code: resolve_exit_code(verdict, None).unwrap_or(70),
            interrupt_kind: None,
            handle: None,
            summary: summary.into(),
            findings,
            candidates: Vec::new(),
            missing_slots,
            next_actions,
            proof_scope: None,
            evidence_ref: None,
            issues: Vec::new(),
        }
    }

    /// 事前・CLI 入力エラー用封筒（単一 `IssueItem` 付き）。
    pub fn error(
        command: impl Into<String>,
        verdict: Verdict,
        summary: impl Into<String>,
        issues: Vec<IssueItem>,
    ) -> Self {
        let mut env = Self::noncompute(
            command,
            verdict,
            summary,
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        env.issues = issues;
        env
    }

    /// 協調中断（SIGTERM / SIGINT / Timeout）用の非計算・事前中断封筒。
    pub fn interrupted(
        command: impl Into<String>,
        interrupt_kind: InterruptKind,
        summary: impl Into<String>,
    ) -> Self {
        Self {
            format: RESPONSE_FORMAT.to_owned(),
            semantics: RESPONSE_SEMANTICS.to_owned(),
            command: command.into(),
            verdict: Verdict::Interrupted,
            exit_code: resolve_exit_code(Verdict::Interrupted, Some(interrupt_kind)).unwrap_or(130),
            interrupt_kind: Some(interrupt_kind),
            handle: None,
            summary: summary.into(),
            findings: Vec::new(),
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            proof_scope: None,
            evidence_ref: None,
            issues: Vec::new(),
        }
    }

    /// 計算結果または非計算応答のフィールド整合・null 規則・空ファイバー規律を強制して検証する。
    pub fn validate(&self, is_compute_command: bool) -> IrResult<()> {
        if self.format != RESPONSE_FORMAT {
            return Err(IrError::invalid_envelope(format!(
                "invalid envelope format `{}`, expected `{RESPONSE_FORMAT}`",
                self.format
            )));
        }
        if self.semantics != RESPONSE_SEMANTICS {
            return Err(IrError::invalid_envelope(format!(
                "invalid envelope semantics `{}`, expected `{RESPONSE_SEMANTICS}`",
                self.semantics
            )));
        }
        let expected_exit = resolve_exit_code(self.verdict, self.interrupt_kind)?;
        if self.exit_code != expected_exit {
            return Err(IrError::invalid_envelope(format!(
                "verdict `{}` expects exit_code `{expected_exit}`, found `{}`",
                self.verdict.as_str(),
                self.exit_code
            )));
        }

        let is_precompute_resource_limit = self.verdict == Verdict::Undetermined
            && self.handle.is_none()
            && self.evidence_ref.is_none()
            && self.proof_scope.is_none()
            && self.findings.iter().any(|f| {
                f.code == FindingCode::Undetermined(UndeterminedCode::ResourceLimitExceeded)
            });
        let expect_compute_fields = is_compute_command
            && self.verdict.is_compute_outcome()
            && self.verdict != Verdict::Interrupted
            && !is_precompute_resource_limit;
        let is_show_or_explain = matches!(self.command.as_str(), "show" | "explain")
            && self.verdict == Verdict::Established;
        if self.verdict == Verdict::Interrupted {
            if self.handle.is_some() || self.evidence_ref.is_some() {
                return Err(IrError::invalid_envelope(
                    "interrupted outcome must not expose dangling `handle` or `evidence_ref`",
                ));
            }
        } else if expect_compute_fields {
            if self.handle.is_none() || self.evidence_ref.is_none() || self.proof_scope.is_none() {
                return Err(IrError::invalid_envelope(
                    "compute outcome must populate `handle`, `evidence_ref`, and `proof_scope`",
                ));
            }
        } else if !is_show_or_explain
            && (self.handle.is_some() || self.evidence_ref.is_some() || self.proof_scope.is_some())
        {
            return Err(IrError::invalid_envelope(
                "non-compute commands and pre-compute failures must set `handle`, `evidence_ref`, and `proof_scope` to null",
            ));
        }

        if !(is_show_or_explain && self.candidates.len() == 1) {
            for (idx, c) in self.candidates.iter().enumerate() {
                if c.index != idx {
                    return Err(IrError::invalid_envelope(format!(
                        "candidates[{idx}] must have sequential index {idx}, got {}",
                        c.index
                    )));
                }
            }
        }

        for f in &self.findings {
            crate::finding_detail::validate_finding_detail(f)?;
        }

        if !is_show_or_explain {
            let empty_code = FindingCode::Undetermined(UndeterminedCode::EmptyInterpretationFiber);
            let has_empty_finding = self.findings.iter().any(|f| f.code == empty_code);
            if let Some(ps) = &self.proof_scope {
                if ps.vacuously_true_empty_fiber {
                    if self.verdict != Verdict::Undetermined {
                        return Err(IrError::invalid_envelope(
                            "`vacuously_true_empty_fiber: true` must return `verdict: \"undetermined\"`",
                        ));
                    }
                    if !has_empty_finding {
                        return Err(IrError::invalid_envelope(
                            "`vacuously_true_empty_fiber: true` requires an `empty_interpretation_fiber` finding",
                        ));
                    }
                } else if has_empty_finding {
                    return Err(IrError::invalid_envelope(
                        "finding `empty_interpretation_fiber` requires `proof_scope.vacuously_true_empty_fiber: true`",
                    ));
                }
            } else if has_empty_finding {
                return Err(IrError::invalid_envelope(
                    "finding `empty_interpretation_fiber` requires `proof_scope.vacuously_true_empty_fiber: true`",
                ));
            }
        }
        Ok(())
    }

    pub fn to_wire_json(&self) -> WireJson {
        WireJson::obj([
            ("format", WireJson::Str(self.format.clone())),
            ("semantics", WireJson::Str(self.semantics.clone())),
            ("command", WireJson::Str(self.command.clone())),
            ("verdict", WireJson::Str(self.verdict.as_str().to_owned())),
            ("exit_code", WireJson::Nat(u64::from(self.exit_code))),
            (
                "interrupt_kind",
                self.interrupt_kind
                    .map_or(WireJson::Null, |k| WireJson::Str(k.as_str().to_owned())),
            ),
            (
                "handle",
                self.handle
                    .as_ref()
                    .map_or(WireJson::Null, |h| WireJson::Str(h.clone())),
            ),
            ("summary", WireJson::Str(self.summary.clone())),
            (
                "findings",
                WireJson::Arr(self.findings.iter().map(Finding::to_wire_json).collect()),
            ),
            (
                "candidates",
                WireJson::Arr(
                    self.candidates
                        .iter()
                        .map(CandidateEntry::to_wire_json)
                        .collect(),
                ),
            ),
            (
                "missing_slots",
                WireJson::Arr(
                    self.missing_slots
                        .iter()
                        .map(MissingSlot::to_wire_json)
                        .collect(),
                ),
            ),
            (
                "next_actions",
                WireJson::Arr(
                    self.next_actions
                        .iter()
                        .map(NextAction::to_wire_json)
                        .collect(),
                ),
            ),
            (
                "proof_scope",
                self.proof_scope
                    .as_ref()
                    .map_or(WireJson::Null, ProofScope::to_wire_json),
            ),
            (
                "evidence_ref",
                self.evidence_ref
                    .as_ref()
                    .map_or(WireJson::Null, |e| WireJson::Str(e.clone())),
            ),
            (
                "issues",
                WireJson::Arr(self.issues.iter().map(IssueItem::to_wire_json).collect()),
            ),
        ])
    }

    pub fn to_canonical_json_line(&self, is_compute_command: bool) -> IrResult<String> {
        self.validate(is_compute_command)?;
        self.to_wire_json().try_to_canonical_json_line()
    }

    pub fn from_json_bytes(bytes: &[u8]) -> IrResult<Self> {
        let wire = parse_wire_json(bytes)?;
        Self::from_wire_json(&wire)
    }

    pub fn from_wire_json(v: &WireJson) -> IrResult<Self> {
        let obj = v.as_obj("ResponseEnvelope")?;
        let verdict_s = req_field(obj, "verdict", "ResponseEnvelope")?.as_str("verdict")?;
        let verdict = Verdict::parse(verdict_s)
            .ok_or_else(|| IrError::invalid_envelope(format!("unknown verdict `{verdict_s}`")))?;
        let exit_raw = req_field(obj, "exit_code", "ResponseEnvelope")?.as_u64("exit_code")?;
        let exit_code = u8::try_from(exit_raw)
            .map_err(|_| IrError::invalid_envelope("exit_code exceeds u8"))?;
        let interrupt_kind = opt_str_field(obj, "interrupt_kind", "ResponseEnvelope")?
            .map(|s| {
                InterruptKind::parse(&s).ok_or_else(|| {
                    IrError::invalid_envelope(format!("unknown interrupt_kind `{s}`"))
                })
            })
            .transpose()?;

        let findings_raw = req_field(obj, "findings", "ResponseEnvelope")?.as_arr("findings")?;
        let mut findings = Vec::with_capacity(findings_raw.len());
        for f in findings_raw {
            findings.push(Finding::from_wire_json(f)?);
        }

        let candidates_raw =
            req_field(obj, "candidates", "ResponseEnvelope")?.as_arr("candidates")?;
        let mut candidates = Vec::with_capacity(candidates_raw.len());
        for c in candidates_raw {
            candidates.push(CandidateEntry::from_wire_json(c)?);
        }

        let missing_raw =
            req_field(obj, "missing_slots", "ResponseEnvelope")?.as_arr("missing_slots")?;
        let mut missing_slots = Vec::with_capacity(missing_raw.len());
        for m in missing_raw {
            missing_slots.push(MissingSlot::from_wire_json(m)?);
        }

        let actions_raw =
            req_field(obj, "next_actions", "ResponseEnvelope")?.as_arr("next_actions")?;
        let mut next_actions = Vec::with_capacity(actions_raw.len());
        for a in actions_raw {
            next_actions.push(NextAction::from_wire_json(a)?);
        }

        let proof_scope = match obj.get("proof_scope") {
            None | Some(WireJson::Null) => None,
            Some(ps) => Some(ProofScope::from_wire_json(ps)?),
        };

        let issues_raw = req_field(obj, "issues", "ResponseEnvelope")?.as_arr("issues")?;
        let mut issues = Vec::with_capacity(issues_raw.len());
        for i in issues_raw {
            issues.push(IssueItem::from_wire_json(i)?);
        }

        Ok(Self {
            format: req_field(obj, "format", "ResponseEnvelope")?
                .as_str("format")?
                .to_owned(),
            semantics: req_field(obj, "semantics", "ResponseEnvelope")?
                .as_str("semantics")?
                .to_owned(),
            command: req_field(obj, "command", "ResponseEnvelope")?
                .as_str("command")?
                .to_owned(),
            verdict,
            exit_code,
            interrupt_kind,
            handle: opt_str_field(obj, "handle", "ResponseEnvelope")?,
            summary: req_field(obj, "summary", "ResponseEnvelope")?
                .as_str("summary")?
                .to_owned(),
            findings,
            candidates,
            missing_slots,
            next_actions,
            proof_scope,
            evidence_ref: opt_str_field(obj, "evidence_ref", "ResponseEnvelope")?,
            issues,
        })
    }
}

/// `evidence.json` 内の適用条件検査項目（`results.md §3`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApplicabilityCheck {
    pub name: String,
    pub passed: bool,
    pub detail: String,
}

impl ApplicabilityCheck {
    pub fn to_wire_json(&self) -> WireJson {
        WireJson::obj([
            ("name", WireJson::Str(self.name.clone())),
            ("passed", WireJson::Bool(self.passed)),
            ("detail", WireJson::Str(self.detail.clone())),
        ])
    }

    pub fn from_wire_json(v: &WireJson) -> IrResult<Self> {
        let obj = v.as_obj("ApplicabilityCheck")?;
        Ok(Self {
            name: req_field(obj, "name", "ApplicabilityCheck")?
                .as_str("ApplicabilityCheck.name")?
                .to_owned(),
            passed: req_field(obj, "passed", "ApplicabilityCheck")?
                .as_bool("ApplicabilityCheck.passed")?,
            detail: req_field(obj, "detail", "ApplicabilityCheck")?
                .as_str("ApplicabilityCheck.detail")?
                .to_owned(),
        })
    }
}

/// 分離保存する詳細監査証跡（`.archsig/evidence/<handle>.json`、`results.md §3`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvidenceDoc {
    pub inputs: WireJson,
    pub ir_digest: String,
    pub applicability_checks: Vec<ApplicabilityCheck>,
    pub certificates: BTreeMap<String, WireJson>,
    pub reevaluation: WireJson,
}

impl EvidenceDoc {
    pub fn to_wire_json(&self) -> WireJson {
        WireJson::obj([
            ("inputs", self.inputs.clone()),
            ("ir_digest", WireJson::Str(self.ir_digest.clone())),
            (
                "applicability_checks",
                WireJson::Arr(
                    self.applicability_checks
                        .iter()
                        .map(ApplicabilityCheck::to_wire_json)
                        .collect(),
                ),
            ),
            (
                "certificates",
                WireJson::Obj(self.certificates.clone().into()),
            ),
            ("reevaluation", self.reevaluation.clone()),
        ])
    }

    pub fn from_wire_json(v: &WireJson) -> IrResult<Self> {
        let obj = v.as_obj("EvidenceDoc")?;
        let inputs = req_field(obj, "inputs", "EvidenceDoc")?.clone();
        let ir_digest = req_field(obj, "ir_digest", "EvidenceDoc")?
            .as_str("EvidenceDoc.ir_digest")?
            .to_owned();
        let checks_raw = req_field(obj, "applicability_checks", "EvidenceDoc")?
            .as_arr("EvidenceDoc.applicability_checks")?;
        let mut applicability_checks = Vec::with_capacity(checks_raw.len());
        for c in checks_raw {
            applicability_checks.push(ApplicabilityCheck::from_wire_json(c)?);
        }
        let certificates = req_field(obj, "certificates", "EvidenceDoc")?
            .as_obj("EvidenceDoc.certificates")?
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let reevaluation = req_field(obj, "reevaluation", "EvidenceDoc")?.clone();
        Ok(Self {
            inputs,
            ir_digest,
            applicability_checks,
            certificates,
            reevaluation,
        })
    }

    pub fn to_pretty_json(&self) -> String {
        self.to_wire_json().to_pretty_json()
    }

    pub fn try_to_pretty_json(&self) -> IrResult<String> {
        self.to_wire_json().try_to_pretty_json()
    }

    pub fn from_json_bytes(bytes: &[u8]) -> IrResult<Self> {
        let wire = parse_wire_json(bytes)?;
        Self::from_wire_json(&wire)
    }
}
