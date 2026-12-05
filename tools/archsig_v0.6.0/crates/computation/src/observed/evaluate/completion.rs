//! 元の有限slotの共有assignmentごとに選択した問い全体を評価する。
use super::*;
use crate::observed::call::CompletionMode;
use crate::observed::value_equality;
mod witness;
impl Evaluator<'_, '_> {
    fn completion_observe(&self, _phase: &'static str, _index: usize) {
        #[cfg(test)]
        data::observe_actual(self.declaration.span, self.graph.active, _phase, _index);
    }
    fn completion_reset(&mut self, context: super::super::call::Context) {
        self.graph.active = context;
        self.bindings.clear();
        self.lexical.clear();
        self.formal.clear();
        self.sources.clear();
        self.completed.clear();
        self.answer_evaluation = None;
        self.base = Scope::default();
        self.base.readings.insert(self.declaration.reading.clone());
        self.environment.state.merge_architecture_scope(&mut self.base);
        self.base.completions |= context.case.is_some();
    }
    pub(super) fn complete_answer(
        &mut self,
        observed: Result<Answer, Failure>,
        params: &[Param],
        guard: Option<usize>,
        body: usize,
        role: Option<Role>,
    ) -> Result<Answer, Failure> {
        let root = self.graph.active;
        if root.case.is_some() {
            return observed;
        }
        if let Ok(answer) = &observed
            && answer.status != Decision::Undetermined
        {
            // 理由の有無にかかわらず、原式で確定した値・反例を追加の導出/再検査より前に保持する。
            // 外側のvalidator callbackは呼ばず、Stop/失敗なら保存もしない。
            self.finish_answer(answer)?;
            self.verified_observed = Some(answer.clone());
            // The checked Answer already establishes the requested value or
            // judgment over its Scope. Missing diagnostics do not require a
            // second derivation of the same result through every completion.
            return observed;
        }
        self.completion_observe(
            match &observed {
                Ok(_) => "completion_observed_undetermined",
                Err(Failure::NotImplemented { .. }) => "completion_observed_unsupported",
                Err(_) => "completion_observed_failed",
            },
            0,
        );
        let mut roots = Vec::new();
        match &observed {
            Ok(answer) => {
                roots.extend(answer.outputs.get("evaluation").copied());
                roots.extend(answer.claim);
                roots.extend(
                    answer
                        .reasons
                        .iter()
                        .filter(|r| matches!(r.kind, ReasonKind::Missing))
                        .flat_map(|r| r.dependencies.iter().copied()),
                );
            }
            Err(Failure::NotImplemented { .. }) => {
                roots.extend(
                    self.reasons
                        .iter()
                        .flat_map(|r| r.dependencies.iter().copied()),
                );
                roots.extend(self.completed.values().map(|v| v.evaluation));
            }
            Err(_) => return observed,
        }
        roots.sort_by_key(|r| r.0);
        roots.dedup();
        let (fields, _, _) = self
            .environment
            .completion_assignment_slots(self.graph, &roots)?;
        if fields.is_empty() {
            return observed;
        }
        self.completing = true;
        let fixed = self.bindings.clone();
        // 未完成のbaseではcall/反復を出た後の元root固定束縛のみを保持する。
        let fixed: Vec<_> = params
            .iter()
            .filter_map(|p| {
                fixed
                    .iter()
                    .find(|b| {
                        b.name == p.name
                            && (self.environment.object_view_is_bound(p)
                                || self
                                    .request
                                    .arguments
                                    .iter()
                                    .any(|a| a.name == format!("bind.{}", p.name)))
                    })
                    .cloned()
            })
            .collect();
        let mut probe_carried = BTreeMap::new();
        let mut mode = CompletionMode::Assignment;
        loop {
            self.completion_reset(root);
            self.bindings = fixed.clone();
            let (fields, sources, reasons) = match mode {
                CompletionMode::Assignment => self
                    .environment
                    .completion_assignment_slots(self.graph, &roots)?,
                CompletionMode::FiniteDomain => {
                    self.environment.completion_slots(self.graph, &roots)?
                }
            };
            if fields.is_empty() {
                return observed;
            }
            self.completion_observe("completion_probe_restart", fields.len());
            let metadata = self.environment.completion_assignment_context(&fields)?;
            let mut scope = self.base.clone();
            scope.completions = true;
            scope.merge(&metadata.scope);
            for binding in &fixed {
                self.tick(Checkpoint::FiniteIteration)?;
                scope.merge(&self.graph.get(binding.value)?.scope);
            }
            let mut support = Support::from(metadata.support);
            for &r in &roots {
                scope.merge(&self.graph.get(r)?.scope);
                support = Support::sum(vec![], [support, self.graph.get(r)?.support.clone()]);
            }

            let unbound: Vec<_> = params
                .iter()
                .filter(|p| !fixed.iter().any(|b| b.name == p.name))
                .map(|p| (p.name.clone(), p.ty.erase()))
                .collect();
            let location = Location::Law {
                span: self.environment.indexes.inputs.law().exprs()[body].span,
            };
            let seed = self.push(Node {
                ty: NodeType::Expression(
                    self.environment
                        .indexes
                        .inputs
                        .law()
                        .expr_type(body)
                        .ok_or_else(|| Failure::Internal(internal!("補完元型がない")))?
                        .clone(),
                ),
                payload: Some(Payload::CompletionSeed {
                    mode,
                    location: location.clone(),
                    parameters: unbound.clone(),
                    bindings: fixed.clone(),
                    roots: roots.clone(),
                    fields: fields.clone(),
                    sources: sources.clone(),
                }),
                rule: Rule::Input {
                    kind: "law",
                    location: location.clone(),
                },
                arguments: fixed
                    .iter()
                    .map(|b| b.value)
                    .chain(roots.iter().copied())
                    .chain(sources.iter().copied())
                    .collect(),
                support: vec![].into(),
                evidence: vec![],
                judgment: None,
                scope: scope.clone(),
                reasons: reasons.clone(),
            })?;
            if mode == CompletionMode::Assignment
                && let Ok(answer) = &observed
            {
                match self.probe_completion_pair(answer, seed, &support, &scope, &probe_carried)? {
                    witness::ProbeOutcome::Pair(augmented) => return Ok(augmented),
                    witness::ProbeOutcome::Discover {
                        roots: discovered,
                        carried,
                    } => {
                        roots.extend(discovered);
                        roots.sort_by_key(|r| r.0);
                        roots.dedup();
                        probe_carried = carried;
                        continue;
                    }
                    witness::ProbeOutcome::NoPair => {}
                }
            }
            if mode == CompletionMode::Assignment {
                mode = CompletionMode::FiniteDomain;
                continue;
            }
            self.completion_observe("completion_before_full_domain", 0);
            self.tick(Checkpoint::FiniteIteration)?;
            let ty = self.environment.completion_assignment_type(&fields)?;
            #[cfg(test)]
            let (span, context) = (self.declaration.span, root);
            #[cfg(test)]
            let previous = data::evaluation_context(Some((span, context)));
            let assignments =
                self.environment
                    .completion_assignments(&fields, &mut |_phase, _index| {
                        #[cfg(test)]
                        if _phase != "reference_constraints" {
                            data::observe_actual(span, context, "completion_enum", _index);
                        }
                    });
            #[cfg(test)]
            data::evaluation_context(previous);
            let assignments = assignments?;
            let mut members = Vec::new();
            for value in assignments.values {
                self.tick(Checkpoint::FiniteIteration)?;
                members.push(self.value(
                    value,
                    Rule::Construction("domain"),
                    vec![seed],
                    support.clone(),
                    scope.clone(),
                )?);
            }
            let domain = self.push(Node {
                ty: NodeType::Domain,
                payload: Some(Payload::Domain {
                    ty: ty.clone(),
                    elements: members.clone(),
                }),
                rule: Rule::Construction("domain"),
                arguments: std::iter::once(seed)
                    .chain(members.iter().copied())
                    .collect(),
                support: support.clone().into(),
                evidence: vec![],
                judgment: None,
                scope: scope.clone(),
                reasons: vec![],
            })?;
            let mut cases = Vec::new();
            let mut propositions = Vec::new();
            let mut case_values = Vec::new();
            let mut applicability = None;
            let mut added = false;
            let mut all_scope = scope.clone();
            let mut all_support = support.clone();
            let mut all_reasons = reasons.clone();
            for member in members {
                self.completion_observe("completion_case", cases.len());
                self.tick(Checkpoint::FiniteIteration)?;
                let values = if fields.len() == 1 {
                    vec![self.graph.scalar(member)?.clone()]
                } else {
                    let Scalar::Tuple(values) = self.graph.scalar(member)? else {
                        return Err(Failure::Internal(internal!("補完tupleがない")));
                    };
                    values.clone()
                };
                let mut refs = Vec::new();
                for (value, &source) in values.into_iter().zip(&sources) {
                    refs.push(self.value(
                        value,
                        Rule::Construction("domain"),
                        vec![seed, domain, member, source],
                        support.clone(),
                        scope.clone(),
                    )?);
                }
                let index = self.graph.cases.len();
                self.graph.append_case(super::super::call::CompletionCase {
                    caller: root,
                    seed,
                    origin: super::super::call::CompletionOrigin::Domain(domain),
                    member,
                    values: refs.clone(),
                });
                self.completion_reset(super::super::call::Context {
                    case: Some(index),
                    ..root
                });
                let evaluated = if self.is_family(params) {
                    self.family_answer(params, guard, body, role)
                } else {
                    self.answer(params, guard, body, role)
                };
                let mut discovered_roots = Vec::new();
                match &evaluated {
                    Ok(answer) => {
                        discovered_roots.extend(answer.outputs.get("evaluation").copied());
                        discovered_roots.extend(answer.claim);
                        discovered_roots.extend(
                            answer
                                .reasons
                                .iter()
                                .flat_map(|r| r.dependencies.iter().copied()),
                        );
                    }
                    Err(Failure::NotImplemented { .. }) => {
                        discovered_roots.extend(
                            self.reasons
                                .iter()
                                .flat_map(|r| r.dependencies.iter().copied()),
                        );
                        discovered_roots.extend(self.completed.values().map(|v| v.evaluation));
                    }
                    Err(_) => {}
                }
                self.completion_reset(root);
                self.bindings = fixed.clone();
                let (new_fields, _, _) = self
                    .environment
                    .completion_slots(self.graph, &discovered_roots)?;
                if new_fields.iter().any(|f| !fields.contains(f)) {
                    for (field, reference) in fields.iter().zip(&refs) {
                        probe_carried.insert(field.clone(), self.graph.scalar(*reference)?.clone());
                    }
                    mode = CompletionMode::Assignment;
                    roots.extend(discovered_roots);
                    roots.sort_by_key(|r| r.0);
                    roots.dedup();
                    added = true;
                    break;
                }
                let answer = evaluated?;
                let Some(&evaluation) = answer.outputs.get("evaluation") else {
                    // 未対応のcaseを完成したwholeへ昇格せず、元の未決を返す。
                    return observed;
                };
                all_scope.merge(&answer.scope);
                all_support = Support::sum(
                    vec![],
                    [all_support, self.graph.get(evaluation)?.support.clone()],
                );
                all_reasons.extend(self.graph.get(evaluation)?.reasons.iter().cloned());
                all_reasons.extend(answer.reasons);
                if let Some(proposition) = answer.claim {
                    let node = self.graph.get(proposition)?;
                    all_scope.merge(&node.scope);
                    all_support = Support::sum(vec![], [all_support, node.support.clone()]);
                    all_reasons.extend(node.reasons.iter().cloned());
                }
                let Some(Payload::Evaluation {
                    applicability: case_applicability,
                    ..
                }) = &self.graph.get(evaluation)?.payload
                else {
                    return Err(Failure::Internal(internal!("補完caseが評価でない")));
                };
                applicability = Some(match applicability {
                    None => *case_applicability,
                    Some(previous) if previous == *case_applicability => previous,
                    Some(_) => "undetermined",
                });
                cases.push(evaluation);
                propositions.extend(answer.claim);
                case_values.push(refs);
                self.tick(Checkpoint::FiniteIteration)?;
            }
            if added {
                continue;
            }
            if cases.is_empty() {
                return Err(Failure::Internal(internal!("補完case集合が空")));
            }

            let result_values: Vec<_> = cases
                .iter()
                .map(|r| match &self.graph.get(*r)?.payload {
                    Some(Payload::Evaluation { value, .. }) => Ok(*value),
                    _ => Err(Failure::Internal(internal!("補完caseが評価でない"))),
                })
                .collect::<Result<_, _>>()?;
            let scalar_values = result_values
                .iter()
                .map(|v| v.map(|r| self.graph.scalar(r)).transpose())
                .collect::<Result<Vec<_>, _>>()?;
            let outcome = value_equality::all_cases(
                &scalar_values,
                self.environment.indexes.inputs.law(),
                self.control,
            )?;
            if outcome.unsupported {
                all_reasons.push(
                    crate::observed::environment::completion::value_comparison_reason(
                        self.request,
                        self.environment
                            .indexes
                            .inputs
                            .law()
                            .expr_type(body)
                            .ok_or_else(|| Failure::Internal(internal!("補完元型がない")))?,
                        &location,
                        seed,
                    ),
                );
            }
            crate::observed::environment::completion::canonical_reasons(
                &mut all_reasons,
                self.control,
            )?;
            let known = outcome.value;
            let mut evidence = Vec::new();
            if known.is_some() {
                self.completion_observe("completion_coverage", 0);
                self.tick(Checkpoint::FiniteIteration)?;
                evidence.push(
                    self.push(Node {
                        ty: NodeType::Evidence,
                        payload: Some(Payload::FiniteExhaustion {
                            domain,
                            checked: cases.len(),
                            instances: cases.clone(),
                        }),
                        rule: Rule::Construction("evidence"),
                        arguments: std::iter::once(seed)
                            .chain([domain])
                            .chain(cases.iter().copied())
                            .collect(),
                        support: all_support.clone().into(),
                        evidence: vec![],
                        judgment: None,
                        scope: all_scope.clone(),
                        reasons: vec![],
                    })?,
                );
            } else {
                if let Some((i, j)) = outcome.pair {
                    self.completion_observe("completion_pair", 0);
                    self.tick(Checkpoint::FiniteIteration)?;
                    evidence.push(
                        self.push(Node {
                            ty: NodeType::Evidence,
                            payload: Some(Payload::CompletionPair {
                                fields: fields.clone(),
                                first: case_values[i].clone(),
                                second: case_values[j].clone(),
                                first_result: cases[i],
                                second_result: cases[j],
                            }),
                            rule: Rule::Construction("evidence"),
                            arguments: std::iter::once(seed)
                                .chain([domain, cases[i], cases[j]])
                                .chain(case_values[i].iter().copied())
                                .chain(case_values[j].iter().copied())
                                .collect(),
                            support: all_support.clone().into(),
                            evidence: vec![],
                            judgment: None,
                            scope: all_scope.clone(),
                            reasons: vec![],
                        })?,
                    );
                }
            }
            self.completion_observe("completion_aggregate", 0);
            self.tick(Checkpoint::FiniteIteration)?;
            let value = known
                .map(|value| {
                    self.push(Node {
                        ty: NodeType::Value(value.ty()),
                        payload: Some(Payload::scalar(value)),
                        rule: Rule::Construction("evaluation"),
                        arguments: std::iter::once(seed)
                            .chain([domain])
                            .chain(cases.iter().copied())
                            .collect(),
                        support: all_support.clone().into(),
                        evidence: evidence.clone(),
                        judgment: None,
                        scope: all_scope.clone(),
                        reasons: vec![],
                    })
                })
                .transpose()?;
            let evaluation = self.push_law_evaluation(Node {
                ty: NodeType::Evaluation(
                    self.environment
                        .indexes
                        .inputs
                        .law()
                        .expr_type(body)
                        .unwrap()
                        .clone(),
                ),
                payload: Some(Payload::Evaluation {
                    environment: self.environment.state.architecture_ref(),
                    expression: seed,
                    bindings: fixed.clone(),
                    parts: vec![Part {
                        location: location.clone(),
                        value,
                        residual: None,
                        children: cases.clone(),
                    }],
                    value,
                    applicability: applicability
                        .ok_or_else(|| Failure::Internal(internal!("補完case集合が空")))?,
                }),
                rule: Rule::Construction("evaluation"),
                arguments: std::iter::once(seed)
                    .chain([domain])
                    .chain(cases.iter().copied())
                    .chain(propositions.iter().copied())
                    .collect(),
                support: all_support.clone().into(),
                evidence: evidence.clone(),
                judgment: None,
                scope: all_scope.clone(),
                reasons: all_reasons.clone(),
            })?;
            let status = if self.request.kind == QuestionKind::Evaluate {
                if value.is_some() {
                    Decision::Established
                } else {
                    Decision::Undetermined
                }
            } else {
                match self.graph.boolean(value)? {
                    Some(true) => Decision::Established,
                    Some(false) => Decision::Refuted,
                    None => Decision::Undetermined,
                }
            };
            let mut outputs = BTreeMap::from([("evaluation".into(), evaluation)]);
            let claim = if self.request.kind == QuestionKind::Evaluate {
                if let Some(value) = value {
                    outputs.insert("value".into(), value);
                }
                None
            } else {
                let guard = guard
                    .map(|id| {
                        self.push(Node {
                            ty: NodeType::Expression(Type::Bool),
                            payload: Some(Payload::CompletionSeed {
                                mode,
                                location: Location::Law {
                                    span: self.environment.indexes.inputs.law().exprs()[id].span,
                                },
                                parameters: unbound.clone(),
                                bindings: fixed.clone(),
                                roots: roots.clone(),
                                fields: fields.clone(),
                                sources: sources.clone(),
                            }),
                            rule: Rule::Input {
                                kind: "law",
                                location: Location::Law {
                                    span: self.environment.indexes.inputs.law().exprs()[id].span,
                                },
                            },
                            arguments: fixed
                                .iter()
                                .map(|b| b.value)
                                .chain(roots.iter().copied())
                                .chain(sources.iter().copied())
                                .collect(),
                            support: vec![].into(),
                            evidence: vec![],
                            judgment: None,
                            scope: scope.clone(),
                            reasons: reasons.clone(),
                        })
                    })
                    .transpose()?;
                let instance = self.push(Node {
                    ty: NodeType::LawInstance,
                    payload: Some(Payload::CompletionInstance {
                        name: self.declaration.name.clone(),
                        role: match role.unwrap() {
                            Role::Required => "required",
                            Role::Optional => "optional",
                        },
                        bindings: fixed.clone(),
                        guard,
                        body: seed,
                        occurrence: Location::Law {
                            span: self.declaration.span,
                        },
                    }),
                    rule: Rule::Construction("law_instance"),
                    arguments: std::iter::once(seed)
                        .chain(guard)
                        .chain(propositions)
                        .collect(),
                    support: all_support.clone().into(),
                    evidence: vec![],
                    judgment: None,
                    scope: all_scope.clone(),
                    reasons: vec![],
                })?;
                let proposition = self.push(Node {
                    ty: NodeType::Proposition,
                    payload: Some(Payload::Proposition { instance }),
                    rule: Rule::Construction("proposition"),
                    arguments: vec![instance, evaluation],
                    support: all_support.into(),
                    evidence: evidence.clone(),
                    judgment: Some(Judgment {
                        status,
                        evidence: evidence.clone(),
                        reasons: all_reasons.clone(),
                    }),
                    scope: all_scope.clone(),
                    reasons: all_reasons.clone(),
                })?;
                outputs.insert("proposition".into(), proposition);
                Some(proposition)
            };
            return Ok(Answer {
                id: self.request.id.clone(),
                status,
                outputs,
                claim,
                evidence,
                reasons: all_reasons,
                scope: all_scope,
            });
        }
    }
}
