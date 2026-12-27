//! SHIGURE `SilenceReason` / `UndeterminedCode` 統一変換および判定不能 Finding / NextAction ヘルパ。

use archsig_ir::{
    Finding, FindingCode, FindingKind, HumanGate, MissingSlot, NextAction, ResourceLimitInfo,
    Severity, UndeterminedCode, UnifiedIr, WireJson,
};
use archsig_shigure::ir::result::SilenceReason;

pub(crate) fn build_adjust_limit_action(
    limit_name: &str,
    current: u64,
    observed: u64,
) -> NextAction {
    if matches!(
        limit_name,
        "max_view_depth" | "max_eval_expr_depth" | "constraint_lowering_depth"
    ) {
        return NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec![
                "reduce_recursion_depth".to_owned(),
                "simplify_scope".to_owned(),
            ],
            reason: format!(
                "fixed recursion guard `{limit_name}` ({current}) exceeded (observed {observed}); reduce expression or data nesting depth"
            ),
        };
    }
    if matches!(
        limit_name,
        "max_cech_simplices" | "max_eval_steps" | "max_expand_rounds" | "max_poly_lower_steps"
    ) {
        let guidance = match limit_name {
            "max_cech_simplices" => {
                "reduce overlapping `expose` patches or split the workspace scope"
            }
            "max_eval_steps" => {
                "simplify expression complexity or reduce non-memoizable recursive/Fn evaluation volume"
            }
            "max_poly_lower_steps" => "simplify polynomial constraint or view nesting complexity",
            _ => "reduce constraint complexity or split the workspace scope",
        };
        return NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec!["simplify_scope".to_owned()],
            reason: format!(
                "fixed guard `{limit_name}` ({current}) exceeded (observed {observed}); {guidance}"
            ),
        };
    }
    let suggested = observed.max(current.saturating_mul(2)).max(2);
    NextAction::AdjustLimit {
        limit_name: limit_name.to_owned(),
        current,
        observed,
        command: format!("--limit {limit_name}={suggested}"),
    }
}

/// SHIGURE の `SilenceReason` を `computations.md §3.1` 全 26 種 `UndeterminedCode` と `NextAction` へ写像する。
pub fn map_silence_reason(reason: &SilenceReason) -> (UndeterminedCode, String, Vec<NextAction>) {
    let code = UndeterminedCode::parse(reason.code())
        .unwrap_or(UndeterminedCode::ApplicabilityConditionNotMet);
    match reason {
        SilenceReason::UnobservedDependency { slots } => (
            code,
            format!("unobserved dependencies remain: {}", slots.join(", ")),
            vec![NextAction::RunCommand {
                command: "archsig plan-obs --from <handle>".to_owned(),
                reason: "missing slot(s) must be observed before definitive verification"
                    .to_owned(),
            }],
        ),
        SilenceReason::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        } => (
            UndeterminedCode::ResourceLimitExceeded,
            detail.clone(),
            vec![build_adjust_limit_action(limit_name, *limit, *observed)],
        ),
        SilenceReason::GuardedOperationRequiresModelCheck {
            guarded_operations,
            detail,
        } => (
            UndeterminedCode::GuardedOperationRequiresModelCheck,
            detail.clone(),
            vec![NextAction::RunTla {
                command:
                    "archsig tla export --law-module <MOD> --out .archsig/tla/run1 --create-parents"
                        .to_owned(),
                reason: format!(
                    "guarded operation(s) [{}] require bounded TLA+ model checking",
                    guarded_operations.join(", ")
                ),
            }],
        ),
        SilenceReason::ApplicabilityConditionNotMet { detail, .. } => (
            UndeterminedCode::ApplicabilityConditionNotMet,
            detail.clone(),
            default_next_actions_for_undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                detail,
            ),
        ),
        other => {
            let detail = format_silence_reason_plain(other);
            let acts = default_next_actions_for_undetermined(code, &detail);
            (code, detail, acts)
        }
    }
}

fn format_coeff_domain_plain(domain: &archsig_shigure::ir::term::CoeffDomain) -> String {
    match domain {
        archsig_shigure::ir::term::CoeffDomain::Z => "Z".to_owned(),
        archsig_shigure::ir::term::CoeffDomain::Q => "Q".to_owned(),
        archsig_shigure::ir::term::CoeffDomain::Fp(p) => format!("Fp({p})"),
    }
}

fn format_point_domain_plain(pd: &archsig_shigure::ir::change::PointDomain) -> String {
    match pd {
        archsig_shigure::ir::change::PointDomain::AlgebraicClosure => "Q_bar".to_owned(),
        archsig_shigure::ir::change::PointDomain::RationalPoints => "Q".to_owned(),
        archsig_shigure::ir::change::PointDomain::IntegerPoints => "Z".to_owned(),
        archsig_shigure::ir::change::PointDomain::FiniteFieldPoints(p) => format!("Fp({p})"),
        archsig_shigure::ir::change::PointDomain::UniversalRing => "universal_ring".to_owned(),
    }
}

fn format_silence_reason_plain(reason: &SilenceReason) -> String {
    let code = reason.code();
    match reason {
        SilenceReason::UnobservedDependency { slots } => {
            format!("{code}: unobserved slot(s): {}", slots.join(", "))
        }
        SilenceReason::NonLinearRationalOrIntegerExistence {
            point_domain,
            detail,
        } => {
            format!(
                "{code} (domain={}): {detail}",
                format_point_domain_plain(point_domain)
            )
        }
        SilenceReason::UnsupportedCoeffRing { domain, detail } => {
            format!(
                "{code} (domain={}): {detail}",
                format_coeff_domain_plain(domain)
            )
        }
        SilenceReason::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        } => {
            format!("{code} ({limit_name}: observed={observed} > limit={limit}): {detail}")
        }
        SilenceReason::GuardedOperationRequiresModelCheck {
            guarded_operations,
            detail,
        } => {
            format!("{code} (ops=[{}]): {detail}", guarded_operations.join(", "))
        }
        SilenceReason::ApplicabilityConditionNotMet { condition, detail } => {
            format!("{code} ({condition}): {detail}")
        }
        SilenceReason::InfinitePresentationNotFinitelyReducible { detail }
        | SilenceReason::QuotientIdealOutOfScope { detail }
        | SilenceReason::OpenConditionInInteraction { detail }
        | SilenceReason::UnboundedSearchOutOfScope { detail }
        | SilenceReason::ConstructibleStratificationOutOfScope { detail }
        | SilenceReason::FiniteEnumerationOutOfScope { detail }
        | SilenceReason::UniversalRingOutOfScope { detail }
        | SilenceReason::NonNoetherianInfinitePresentation { detail }
        | SilenceReason::SquareZeroConditionViolated { detail }
        | SilenceReason::SyzygyOutOfScope { detail }
        | SilenceReason::ArtinOrderOutOfScope { detail }
        | SilenceReason::DiagnosticsStratificationOutOfScope { detail }
        | SilenceReason::DisconnectedGraphOutOfScope { detail }
        | SilenceReason::UnsupportedCompletionClass { detail }
        | SilenceReason::OperatorNotUniquelyDetermined { detail }
        | SilenceReason::OperatorRevisionReuseRejected { detail } => {
            if detail.is_empty() {
                code.to_owned()
            } else {
                format!("{code}: {detail}")
            }
        }
    }
}

/// 26 種の判定不能コードそれぞれに対して、具体的な回復・次手アクションを生成する。
pub fn default_next_actions_for_undetermined(
    code: UndeterminedCode,
    detail: &str,
) -> Vec<NextAction> {
    match code {
        UndeterminedCode::UnobservedDependency => vec![NextAction::RunCommand {
            command: "archsig plan-obs --from <handle>".to_owned(),
            reason: format!("collect missing observations via archsig plan-obs ({detail})"),
        }],
        UndeterminedCode::GuardedOperationRequiresModelCheck
        | UndeterminedCode::IntegerInequalityOutOfScope
        | UndeterminedCode::RationalChangeQuantification => vec![NextAction::RunTla {
            command:
                "archsig tla export --law-module <MOD> --out .archsig/tla/run1 --create-parents"
                    .to_owned(),
            reason: format!(
                "`{}` requires bounded TLA+ model checking ({detail})",
                code.as_str()
            ),
        }],
        UndeterminedCode::NonlinearPointExistenceOutOfScope
        | UndeterminedCode::ConstructibleStratificationOutOfScope
        | UndeterminedCode::FiniteEnumerationOutOfScope
        | UndeterminedCode::UniversalRingOutOfScope
        | UndeterminedCode::DiagnosticsStratificationOutOfScope
        | UndeterminedCode::UnsupportedCoeffRing
        | UndeterminedCode::QuotientIdealOutOfScope => vec![
            NextAction::RunTla {
                command:
                    "archsig tla export --law-module <MOD> --out .archsig/tla/run1 --create-parents"
                        .to_owned(),
                reason: format!("bounded model-check fallback for `{}`", code.as_str()),
            },
            NextAction::AskHuman {
                gate: HumanGate::ReviewConstraintsOrScope,
                options: vec![
                    "run_bounded_tla".to_owned(),
                    "strengthen_law_linearly".to_owned(),
                    "change_coeff_ring".to_owned(),
                ],
                reason: detail.to_owned(),
            },
        ],
        UndeterminedCode::InfinitePresentationNotFinitelyReducible
        | UndeterminedCode::NonNoetherianInfinitePresentation
        | UndeterminedCode::SquareZeroConditionViolated
        | UndeterminedCode::SyzygyOutOfScope
        | UndeterminedCode::ArtinOrderOutOfScope
        | UndeterminedCode::UnsupportedCompletionClass => vec![NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec![
                "provide_finite_presentation".to_owned(),
                "adjust_truncation_order".to_owned(),
            ],
            reason: detail.to_owned(),
        }],
        UndeterminedCode::OpenConditionInInteraction
        | UndeterminedCode::UnboundedSearchOutOfScope => vec![
            NextAction::RunTla {
                command:
                    "archsig tla export --law-module <MOD> --out .archsig/tla/run1 --create-parents"
                        .to_owned(),
                reason: "bounded search / model check for open or unbounded scope".to_owned(),
            },
            NextAction::AskHuman {
                gate: HumanGate::ReviewConstraintsOrScope,
                options: vec![
                    "provide_bound_or_witness".to_owned(),
                    "review_open_condition".to_owned(),
                ],
                reason: detail.to_owned(),
            },
        ],
        UndeterminedCode::DisconnectedGraphOutOfScope => vec![NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec![
                "add_connecting_map".to_owned(),
                "analyze_components_separately".to_owned(),
            ],
            reason: detail.to_owned(),
        }],
        UndeterminedCode::OperatorNotUniquelyDetermined => vec![
            NextAction::RunCommand {
                command: "archsig plan-obs --interpretation <id>".to_owned(),
                reason: "plan observations to separate candidate operators".to_owned(),
            },
            NextAction::AskHuman {
                gate: HumanGate::ChooseAmongSolutions,
                options: vec![
                    "pick_operator".to_owned(),
                    "add_disambiguating_law".to_owned(),
                ],
                reason: detail.to_owned(),
            },
        ],
        UndeterminedCode::OperatorRevisionReuseRejected => vec![NextAction::RunCommand {
            command: "archsig diff <base> <current>".to_owned(),
            reason: format!("recompute SNF without incompatible decomposition reuse ({detail})"),
        }],
        UndeterminedCode::EmptyInterpretationFiber => vec![
            NextAction::RunCommand {
                command: "archsig triage".to_owned(),
                reason: "diagnose conflicting laws/sources producing empty interpretation fiber"
                    .to_owned(),
            },
            NextAction::AskHuman {
                gate: HumanGate::ReviewConstraintsOrScope,
                options: vec![
                    "relax_incompatible_laws".to_owned(),
                    "inspect_triage_conflicts".to_owned(),
                ],
                reason: detail.to_owned(),
            },
        ],
        UndeterminedCode::VisibilityInsufficient => vec![
            NextAction::RunCommand {
                command: "archsig compose --visibility".to_owned(),
                reason: "run visibility check/composition to resolve interface visibility gap"
                    .to_owned(),
            },
            NextAction::AskHuman {
                gate: HumanGate::AdoptRequiredLaw,
                options: vec![
                    "expose_missing_field".to_owned(),
                    "record_observation".to_owned(),
                ],
                reason: detail.to_owned(),
            },
        ],
        UndeterminedCode::ResourceLimitExceeded => vec![NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec!["raise_limit".to_owned(), "simplify_scope".to_owned()],
            reason: detail.to_owned(),
        }],
        UndeterminedCode::ApplicabilityConditionNotMet => vec![NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec![
                "review_applicability_conditions".to_owned(),
                "provide_missing_inputs".to_owned(),
            ],
            reason: detail.to_owned(),
        }],
    }
}

/// SHIGURE の `SilenceReason` から構造化資源上限情報を抽出する。
pub fn silence_reason_limit_info(reason: &SilenceReason) -> Option<ResourceLimitInfo> {
    match reason {
        SilenceReason::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            ..
        } => Some(ResourceLimitInfo::new(limit_name, *limit, *observed)),
        _ => None,
    }
}

/// SHIGURE の `SilenceReason` から未観測スロット一覧を抽出する。
pub fn silence_reason_unobserved_slots(reason: &SilenceReason) -> &[String] {
    match reason {
        SilenceReason::UnobservedDependency { slots } => slots.as_slice(),
        _ => &[],
    }
}

/// SHIGURE の `SilenceReason` からガード付き操作一覧を抽出する。
pub fn silence_reason_guarded_operations(reason: &SilenceReason) -> &[String] {
    match reason {
        SilenceReason::GuardedOperationRequiresModelCheck {
            guarded_operations, ..
        } => guarded_operations.as_slice(),
        _ => &[],
    }
}

/// 判定不能コードと構造化資源上限情報から回復アクション列を生成する。
pub fn actions_for_undetermined(
    code: UndeterminedCode,
    limit_info: Option<&ResourceLimitInfo>,
    detail: &str,
) -> Vec<NextAction> {
    if let Some(info) = limit_info {
        return vec![build_adjust_limit_action(
            &info.limit_name,
            info.limit,
            info.observed,
        )];
    }
    default_next_actions_for_undetermined(code, detail)
}

/// 欠測スロット列から統一文字列表現 `"@snap/subj.field"` の一覧を作る。
pub(crate) fn missing_slot_labels(missing_slots: &[MissingSlot]) -> Vec<String> {
    missing_slots
        .iter()
        .map(|s| format!("@{}/{}.{}", s.snapshot, s.subject, s.field))
        .collect()
}

pub(crate) fn collect_ir_guarded_operations(ir: &UnifiedIr) -> Vec<String> {
    collect_ir_guarded_operations_in_module(ir, None)
}

pub(crate) fn collect_ir_guarded_operations_in_module(
    ir: &UnifiedIr,
    law_module: Option<&str>,
) -> Vec<String> {
    let mut ops: Vec<String> = ir
        .operation_system
        .operations
        .values()
        .filter(|op| {
            (op.is_guarded || op.when_expr.is_some()) && law_module.is_none_or(|lm| op.module == lm)
        })
        .map(|op| op.qname.clone())
        .collect();
    ops.sort();
    ops.dedup();
    ops
}

/// `SilenceReason` を `finding_detail` 統一スキーマへ変換する。
pub(crate) fn silence_reason_to_finding_detail(
    reason: &SilenceReason,
    missing_slots: &[MissingSlot],
) -> WireJson {
    let (code, detail, _) = map_silence_reason(reason);
    match reason {
        SilenceReason::UnobservedDependency { slots } => {
            let slot_strs = if !missing_slots.is_empty() {
                missing_slot_labels(missing_slots)
            } else {
                slots.clone()
            };
            archsig_ir::finding_detail::unobserved_dependency_detail(detail, slot_strs, &[])
        }
        SilenceReason::NonLinearRationalOrIntegerExistence { point_domain, .. } => {
            archsig_ir::finding_detail::undetermined_detail_with_extras(
                code,
                detail,
                &[("point_domain", point_domain.wire())],
            )
        }
        SilenceReason::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            ..
        } => archsig_ir::finding_detail::undetermined_detail_with_extras(
            code,
            detail,
            &[
                ("limit_name", WireJson::Str(limit_name.clone())),
                ("limit", WireJson::Nat(*limit)),
                ("observed", WireJson::Nat(*observed)),
            ],
        ),
        SilenceReason::UnsupportedCoeffRing { domain, .. } => {
            archsig_ir::finding_detail::undetermined_detail_with_extras(
                code,
                detail,
                &[("coeff_domain", domain.wire())],
            )
        }
        SilenceReason::GuardedOperationRequiresModelCheck {
            guarded_operations, ..
        } => {
            archsig_ir::finding_detail::guarded_ops_detail(detail, guarded_operations.clone(), None)
        }
        SilenceReason::ApplicabilityConditionNotMet { condition, .. } => {
            archsig_ir::finding_detail::undetermined_detail_with_extras(
                code,
                detail,
                &[("condition", WireJson::Str(condition.clone()))],
            )
        }
        _ => archsig_ir::finding_detail::undetermined_detail(code, detail),
    }
}

/// 構造化 `ResourceLimitInfo` を伴う `resource_limit_exceeded` の `Finding` を構築する。
pub fn make_resource_limit_finding(
    id: impl Into<String>,
    title: impl Into<String>,
    detail: impl Into<String>,
    info: &ResourceLimitInfo,
) -> Finding {
    Finding {
        id: id.into(),
        kind: FindingKind::UndeterminedReason,
        severity: Severity::Blocking,
        code: FindingCode::Undetermined(UndeterminedCode::ResourceLimitExceeded),
        title: title.into(),
        detail: archsig_ir::finding_detail::undetermined_detail_with_extras(
            UndeterminedCode::ResourceLimitExceeded,
            detail.into(),
            &[
                ("limit_name", WireJson::Str(info.limit_name.clone())),
                ("limit", WireJson::Nat(info.limit)),
                ("observed", WireJson::Nat(info.observed)),
            ],
        ),
        locations: Vec::new(),
    }
}

/// 判定不能理由用の統一 `Finding` を構築する。
pub fn make_undetermined_finding(
    id: impl Into<String>,
    code: UndeterminedCode,
    title: impl Into<String>,
    detail: impl Into<String>,
    missing_slots: &[MissingSlot],
) -> Finding {
    let d = detail.into();
    let detail_json = match code {
        UndeterminedCode::UnobservedDependency => {
            archsig_ir::finding_detail::unobserved_dependency_detail(
                d,
                missing_slot_labels(missing_slots),
                &[],
            )
        }
        UndeterminedCode::GuardedOperationRequiresModelCheck => {
            archsig_ir::finding_detail::guarded_ops_detail(d, Vec::new(), None)
        }
        _ => archsig_ir::finding_detail::undetermined_detail(code, d),
    };
    Finding {
        id: id.into(),
        kind: FindingKind::UndeterminedReason,
        severity: Severity::Blocking,
        code: FindingCode::Undetermined(code),
        title: title.into(),
        detail: detail_json,
        locations: missing_slots
            .iter()
            .flat_map(|s| s.suggested_locations.iter().cloned())
            .collect(),
    }
}

/// ガード付き操作名リストを明示して `guarded_operation_requires_model_check` の `Finding` を構築する。
pub fn make_guarded_undetermined_finding(
    id: impl Into<String>,
    title: impl Into<String>,
    detail: impl Into<String>,
    mut guarded_operations: Vec<String>,
    snapshot: Option<&str>,
) -> Finding {
    guarded_operations.sort();
    guarded_operations.dedup();
    let d = detail.into();
    Finding {
        id: id.into(),
        kind: FindingKind::UndeterminedReason,
        severity: Severity::Blocking,
        code: FindingCode::Undetermined(UndeterminedCode::GuardedOperationRequiresModelCheck),
        title: title.into(),
        detail: archsig_ir::finding_detail::guarded_ops_detail(d, guarded_operations, snapshot),
        locations: Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn custom_limit_name_preserved_and_none_limit_info_asks_human() {
        let reason = SilenceReason::ResourceLimitExceeded {
            limit_name: "max_grobner_basis_steps".to_owned(),
            limit: 12,
            observed: 42,
            detail: "basis computation exceeded custom step budget".to_owned(),
        };
        let info =
            silence_reason_limit_info(&reason).expect("expected structured ResourceLimitInfo");
        assert_eq!(info.limit_name, "max_grobner_basis_steps");
        assert_eq!(info.limit, 12);
        assert_eq!(info.observed, 42);

        let acts = actions_for_undetermined(
            UndeterminedCode::ResourceLimitExceeded,
            Some(&info),
            "basis computation exceeded custom step budget",
        );
        assert_eq!(
            acts,
            vec![NextAction::AdjustLimit {
                limit_name: "max_grobner_basis_steps".to_owned(),
                current: 12,
                observed: 42,
                command: "--limit max_grobner_basis_steps=42".to_owned(),
            }]
        );

        let finding = make_resource_limit_finding(
            "f_custom_limit",
            "custom limit exceeded",
            "basis computation exceeded custom step budget",
            &info,
        );
        let WireJson::Obj(finding_map) = &finding.detail else {
            panic!("expected WireJson::Obj detail");
        };
        assert_eq!(
            finding_map.get("limit_name"),
            Some(&WireJson::Str("max_grobner_basis_steps".to_owned()))
        );
        assert_eq!(finding_map.get("limit"), Some(&WireJson::Nat(12)));
        assert_eq!(finding_map.get("observed"), Some(&WireJson::Nat(42)));

        let fallback_acts = actions_for_undetermined(
            UndeterminedCode::ResourceLimitExceeded,
            None,
            "resource limit without metadata",
        );
        assert_eq!(fallback_acts.len(), 1);
        assert!(matches!(
            fallback_acts[0],
            NextAction::AskHuman {
                gate: HumanGate::ReviewConstraintsOrScope,
                ..
            }
        ));
    }

    #[test]
    fn guarded_operation_silence_emits_structured_ops_without_detail_scraping() {
        let reason = SilenceReason::GuardedOperationRequiresModelCheck {
            guarded_operations: vec!["M.step_a".to_owned(), "M.step_b".to_owned()],
            detail: "guarded operations exceed uniform algebraic word bound".to_owned(),
        };
        let (code, detail, acts) = map_silence_reason(&reason);
        assert_eq!(code, UndeterminedCode::GuardedOperationRequiresModelCheck);
        assert_eq!(
            detail,
            "guarded operations exceed uniform algebraic word bound"
        );
        assert!(matches!(
            acts.first(),
            Some(NextAction::RunTla { reason, .. })
                if reason.contains("M.step_a") && reason.contains("M.step_b")
        ));

        let detail_json = silence_reason_to_finding_detail(&reason, &[]);
        let WireJson::Obj(detail_map) = &detail_json else {
            panic!("expected WireJson::Obj detail");
        };
        assert_eq!(
            detail_map.get("guarded_operations"),
            Some(&WireJson::Arr(vec![
                WireJson::Str("M.step_a".to_owned()),
                WireJson::Str("M.step_b".to_owned()),
            ]))
        );
    }
}
