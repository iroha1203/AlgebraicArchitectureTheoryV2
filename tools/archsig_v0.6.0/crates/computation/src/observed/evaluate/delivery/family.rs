//! 未束縛有限 Law 族の terminal `check(...)` に対する closed-root delivery。
//! 行ごとに一時 Graph/ValidationCache を解放し、領域と定数メモリで集約する。
use super::super::*;
use super::{
    ClosedAnswer, ClosedBody, FieldReads, RegionOwnership, RootProgress, field_receiver,
    parameter_subject,
};
use crate::observed::call;
use crate::observed::environment::family::{family_decision, family_items, family_type};
use crate::observed::environment::numeric_parameters;
use archsig_input::law::{
    ast::QuantKind,
    ir::Callee,
    model::{Declaration, Signature},
};
use std::collections::BTreeSet;

fn type_has_native_owner(ty: &Type, control: &Control) -> Result<bool, Signal> {
    let mut stack = vec![ty];
    while let Some(current) = stack.pop() {
        control.checkpoint(Checkpoint::FiniteIteration)?;
        match current {
            Type::Owned(..) | Type::Path(..) | Type::Term(..) => return Ok(true),
            Type::Tuple(items) => stack.extend(items),
            Type::List(item) | Type::Set(item) | Type::Option(item) => stack.push(item),
            Type::Map(domain, codomain) => {
                stack.push(domain);
                stack.push(codomain);
            }
            _ => {}
        }
    }
    Ok(false)
}

fn free_parameter_finite_supported(
    param: &Param,
    law: &archsig_input::law::CheckedLaw,
    control: &Control,
) -> Result<bool, Signal> {
    if param.ty != param.ty.erase()
        || !matches!(
            param.ty,
            Type::Unit | Type::Bool | Type::Ref(_) | Type::Data(_)
        )
        || numeric_parameters::numeric_width(&param.ty).is_some()
    {
        return Ok(false);
    }
    let Ok(supported) = crate::observed::finite::supported(&param.ty, law, control) else {
        return Ok(false);
    };
    if !supported {
        return Ok(false);
    }
    let Ok(has_path) = crate::observed::path_value::contains_path(&param.ty, control) else {
        return Ok(false);
    };
    let Ok(has_term) = crate::observed::term::contains(&param.ty, law, control) else {
        return Ok(false);
    };
    Ok(!has_path && !has_term)
}

/// 未束縛有限 Law 族の terminal `check(...)` が closed delivery 可能かを静的に判定し、
/// 参照しうるフィールド読み取り集合を返す。
pub(super) fn closed_family_request_reads<'a>(
    prepared: &'a PreparedObserved,
    request: &'a Request,
    declaration: &'a Declaration,
    control: &Control,
) -> Result<Option<FieldReads<'a>>, Signal> {
    if request.kind != QuestionKind::Check
        || !request.dependencies.is_empty()
        || request
            .constraints
            .iter()
            .any(|constraint| constraint.dynamic)
        || request.arguments.iter().any(|argument| {
            !argument.name.starts_with("bind.")
                || !matches!(argument.value, Selector::Subject { .. })
        })
    {
        return Ok(None);
    }
    let Signature::Law {
        params,
        guard,
        body,
        ..
    } = &declaration.signature
    else {
        return Ok(None);
    };
    let law = prepared.inputs().law();
    let mut unbound_count = 0usize;
    for param in params {
        control.checkpoint(Checkpoint::FiniteIteration)?;
        if param.ty != param.ty.erase() || type_has_native_owner(&param.ty, control)? {
            return Ok(None);
        }
        let is_bound = request
            .arguments
            .iter()
            .any(|arg| arg.name == format!("bind.{}", param.name));
        if !is_bound {
            if !free_parameter_finite_supported(param, law, control)? {
                return Ok(None);
            }
            unbound_count += 1;
        }
    }
    if unbound_count == 0 {
        return Ok(None);
    }

    let mut reads = FieldReads::default();
    let mut visited_views = BTreeSet::new();
    let mut pending = vec![(*body, false)];
    if let Some(guard_id) = guard {
        pending.push((*guard_id, false));
    }
    let program = law.program();
    while let Some((id, in_view)) = pending.pop() {
        control.checkpoint(Checkpoint::FiniteIteration)?;
        let resolved = &program.nodes[id];
        if let ExprKind::Field { base, .. } = resolved.kind {
            if let Some(field) = &resolved.field {
                let receiver = if in_view {
                    None
                } else {
                    field_receiver(program, base, request, control)?
                };
                reads.fields.push((field, receiver));
            } else {
                reads.unknown = true;
            }
        } else if let Some(field) = &resolved.field {
            reads.fields.push((field, None));
        }
        if let Some(lexical) = &resolved.lexical {
            let mut receiver = if in_view {
                None
            } else {
                parameter_subject(request, lexical)
            };
            for projection in &lexical.projections {
                control.checkpoint(Checkpoint::FiniteIteration)?;
                reads.fields.push((&projection.name, receiver.take()));
            }
        }
        if type_has_native_owner(law.expr_type(id).expect("checked expression type"), control)? {
            return Ok(None);
        }
        match &law.exprs()[id].kind {
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit
            | ExprKind::Dotted(_)
            | ExprKind::None(_) => {}
            ExprKind::Group(child) | ExprKind::Some(child) => pending.push((*child, in_view)),
            ExprKind::Unary { operand, .. } => pending.push((*operand, in_view)),
            ExprKind::Binary { lhs, rhs, .. } => {
                pending.push((*lhs, in_view));
                pending.push((*rhs, in_view));
            }
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => {
                pending.push((*base, in_view))
            }
            ExprKind::Family { owner, .. } => pending.push((*owner, in_view)),
            ExprKind::Let { value, body, .. } => {
                pending.push((*value, in_view));
                pending.push((*body, in_view));
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                pending.push((*cond, in_view));
                pending.push((*then_branch, in_view));
                pending.push((*else_branch, in_view));
            }
            ExprKind::ListLit { items, .. }
            | ExprKind::SetLit { items, .. }
            | ExprKind::Tuple(items) => {
                pending.extend(items.iter().map(|item| (*item, in_view)));
            }
            ExprKind::Call { callee, args }
                if args.len() == 1 && matches!(law.expr_type(*callee), Some(Type::Map(..))) =>
            {
                pending.push((*callee, in_view));
                pending.push((args[0], in_view));
            }
            ExprKind::Call { callee, args } => {
                let Some(Callee::View(target)) = program.callees.get(callee) else {
                    return Ok(None);
                };
                if !visited_views.insert(target.as_str()) {
                    return Ok(None);
                }
                let Some(view_decl) = law.declarations().get(target) else {
                    return Ok(None);
                };
                let Signature::View {
                    params: vparams,
                    returns,
                    body: vbody,
                    ..
                } = &view_decl.signature
                else {
                    return Ok(None);
                };
                if type_has_native_owner(returns, control)? {
                    return Ok(None);
                }
                for vparam in vparams {
                    control.checkpoint(Checkpoint::FiniteIteration)?;
                    if vparam.ty != vparam.ty.erase() || type_has_native_owner(&vparam.ty, control)?
                    {
                        return Ok(None);
                    }
                }
                pending.extend(args.iter().map(|arg| (*arg, in_view)));
                pending.push((*vbody, true));
            }
            _ => return Ok(None),
        }
    }
    Ok(Some(reads))
}

impl Evaluator<'_, '_> {
    pub(in crate::observed::evaluate) fn closed_family_root_eligible(
        &self,
        params: &[Param],
        guard: Option<ExprId>,
        body: ExprId,
    ) -> Result<bool, Failure> {
        if self.request.kind != QuestionKind::Check
            || self.completing
            || self.finite_universal.is_some()
            || self.graph.active.frame.is_some()
            || self.graph.active.iteration.is_some()
            || self.graph.active.instance.is_some()
            || self.graph.active.case.is_some()
            || self.request.arguments.iter().any(|argument| {
                !argument.name.starts_with("bind.")
                    || !matches!(argument.value, Selector::Subject { .. })
            })
        {
            return Ok(false);
        }
        let Some(plan) = self.environment.family_plan(self.request)? else {
            return Ok(false);
        };
        Ok(!plan.dependent
            && plan.numeric.is_empty()
            && !plan.unbound.is_empty()
            && plan.guard == guard
            && plan.body == body
            && plan.parameters == params)
    }

    pub(in crate::observed::evaluate) fn closed_family_root_answer(
        &mut self,
        guard: Option<ExprId>,
        body: ExprId,
        role: Option<Role>,
        progress: &mut RootProgress,
    ) -> Result<ClosedAnswer, Failure> {
        let plan = self
            .environment
            .family_plan(self.request)?
            .ok_or_else(|| Failure::Internal(internal!("有限Law族の計画がない")))?;
        let fixed: Vec<_> = plan
            .parameters
            .iter()
            .filter(|p| {
                self.request
                    .arguments
                    .iter()
                    .any(|argument| argument.name == format!("bind.{}", p.name))
            })
            .cloned()
            .collect();
        self.bind(&fixed)?;
        let root = self.graph.active;
        let fixed_bindings = self.bindings.clone();
        let mut raw_scope = self.base.clone();
        self.environment
            .family_merge_scope(&plan, &mut raw_scope, &[], root)?;
        raw_scope.assignments |= !plan.numeric.is_empty();
        let source = self.family_source(body, &plan.free, &raw_scope)?;
        let guard_source = guard
            .map(|g| self.family_source(g, &plan.free, &raw_scope))
            .transpose()?;
        let mut domains = Vec::new();
        let mut all_scope = raw_scope.clone();
        let mut all_support = Support::default();
        for (parameter_index, p) in plan.unbound.iter().enumerate() {
            self.family_observe("family_domain", parameter_index);
            self.tick(Checkpoint::FiniteIteration)?;
            #[cfg(test)]
            let (span, context) = (self.declaration.span, root);
            let enumeration = self
                .environment
                .family_values(&p.ty, &mut |_phase, _index| {
                    #[cfg(test)]
                    data::observe_actual(span, context, "family_enum", _index);
                })?;
            let mut scope = raw_scope.clone();
            scope.merge(&enumeration.scope);
            let domain_support = Support::from(enumeration.support);
            let mut elements = Vec::with_capacity(enumeration.values.len());
            for value in enumeration.values {
                self.tick(Checkpoint::FiniteIteration)?;
                elements.push(self.value(
                    value,
                    Rule::Input {
                        kind: "law",
                        location: Location::Law { span: p.span },
                    },
                    vec![source],
                    domain_support.clone(),
                    scope.clone(),
                )?);
            }
            let arguments = std::iter::once(source)
                .chain(elements.iter().copied())
                .collect();
            let domain = self.push(Node {
                ty: NodeType::Domain,
                payload: Some(Payload::Domain {
                    ty: p.ty.clone(),
                    elements,
                }),
                rule: Rule::Input {
                    kind: "law",
                    location: Location::Law { span: p.span },
                },
                arguments,
                support: domain_support.clone(),
                evidence: vec![],
                judgment: None,
                scope: scope.clone(),
                reasons: vec![],
            })?;
            domains.push(domain);
            all_scope.merge(&scope);
            all_support = Support::sum(vec![], [domain_support, all_support]);
        }
        self.environment
            .family_merge_scope(&plan, &mut all_scope, &domains, root)?;
        self.retained_scope.merge(&all_scope);
        let types: Vec<_> = plan.unbound.iter().map(|p| p.ty.clone()).collect();
        let product = if domains.len() == 1 {
            domains[0]
        } else {
            #[cfg(test)]
            let (span, context) = (self.declaration.span, root);
            let enumeration = self
                .environment
                .family_product(&types, &mut |_phase, _index| {
                    #[cfg(test)]
                    data::observe_actual(span, context, "family_product", _index);
                })?;
            let mut elements = Vec::new();
            for value in enumeration.values {
                self.family_observe("family_product_member", elements.len());
                self.tick(Checkpoint::FiniteIteration)?;
                elements.push(
                    self.value(
                        value,
                        Rule::Input {
                            kind: "law",
                            location: Location::Law {
                                span: self.declaration.span,
                            },
                        },
                        std::iter::once(source)
                            .chain(domains.iter().copied())
                            .collect(),
                        all_support.clone(),
                        all_scope.clone(),
                    )?,
                );
            }
            self.push(Node {
                ty: NodeType::Domain,
                payload: Some(Payload::Domain {
                    ty: family_type(&types),
                    elements: elements.clone(),
                }),
                rule: Rule::Input {
                    kind: "law",
                    location: Location::Law {
                        span: self.declaration.span,
                    },
                },
                arguments: std::iter::once(source)
                    .chain(domains.iter().copied())
                    .chain(elements)
                    .collect(),
                support: all_support.clone(),
                evidence: vec![],
                judgment: None,
                scope: all_scope.clone(),
                reasons: vec![],
            })?
        };
        let Some(Payload::Domain { elements, .. }) = &self.graph.get(product)?.payload else {
            return Err(Failure::Internal(internal!("実直積Domainがない")));
        };
        let members = elements.clone();
        let domain_scope = all_scope.clone();
        let domain_support = all_support.clone();

        self.environment.validation_graph_session(self.graph, || {
            if let Some(guard_source) = guard_source {
                self.environment.validate_at(
                    self.graph,
                    self.graph.get(guard_source)?,
                    guard_source.0,
                )?;
            }
            self.environment
                .validate_at(self.graph, self.graph.get(product)?, product.0)
        })?;
        let row_prefix = self.graph.suffix_checkpoint();
        let mut val_checkpoint = self
            .environment
            .validation_checkpoint(row_prefix.node_len())?;
        let mut ownership = RegionOwnership::new(&row_prefix);
        ownership.scope(self.graph, &self.retained_scope)?;
        let owned_domain_scope = ownership.scope(self.graph, &domain_scope)?;
        ownership.scope(self.graph, &raw_scope)?;
        progress.ownership = Some(ownership);
        progress
            .fold
            .retain_root(owned_domain_scope, domain_support.clone(), vec![]);
        let prefix_scope = self.retained_scope.clone();
        let prefix_reasons = self.reasons.clone();

        let law = self.environment.indexes.inputs.law();
        for (row_index, member) in members.into_iter().enumerate() {
            progress
                .ownership
                .as_mut()
                .expect("closed family ownership")
                .begin_body();
            self.family_observe("family_row", row_index);
            self.tick(Checkpoint::FiniteIteration)?;
            let items = family_items(self.graph.scalar(member)?, types.len())?;
            let index = self.graph.instances.len();
            self.graph.append_instance(call::Instance {
                caller: root,
                source,
                domain: product,
                member,
            });
            self.graph.active = call::Context {
                instance: Some(index),
                ..root
            };
            self.bindings.clear();
            self.base = domain_scope.clone();
            self.lexical.clear();
            self.formal.clear();
            self.sources.clear();
            self.completed.clear();
            self.answer_evaluation = None;
            let row_result = (|| -> Result<Answer, Failure> {
                for p in &plan.parameters {
                    self.tick(Checkpoint::FiniteIteration)?;
                    if plan.numeric.iter().any(|numeric| numeric.name == p.name) {
                        continue;
                    }
                    let value = if let Some(i) = plan.unbound.iter().position(|u| u.name == p.name)
                    {
                        self.value(
                            items[i].clone(),
                            Rule::Input {
                                kind: "law",
                                location: Location::Law { span: p.span },
                            },
                            vec![source, product, member],
                            domain_support.clone(),
                            domain_scope.clone(),
                        )?
                    } else {
                        fixed_bindings
                            .iter()
                            .find(|b| b.name == p.name)
                            .ok_or_else(|| Failure::Internal(internal!("固定bindingがない")))?
                            .value
                    };
                    self.bindings.push(Binding {
                        name: p.name.clone(),
                        ty: p.ty.erase(),
                        value,
                    });
                }
                self.answer(&plan.parameters, guard, body, role)
            })();
            // 未完成 whole の Answer へ最終 row を昇格させない。停止も元 Context へ戻してから伝播する。
            self.graph.active = root;
            self.bindings = fixed_bindings.clone();
            self.base = raw_scope.clone();
            self.sources.clear();
            self.completed.clear();
            self.answer_evaluation = None;
            self.lexical.clear();
            self.formal.clear();
            let row = row_result?;
            let evaluation = row.outputs["evaluation"];
            let Some(Payload::Evaluation { value: v, .. }) = &self.graph.get(evaluation)?.payload
            else {
                return Err(Failure::Internal(internal!("実row適用評価がない")));
            };
            let truth = self.graph.boolean(*v)?;
            let row_support = self.graph.get(evaluation)?.support.clone();

            let ownership = progress
                .ownership
                .as_mut()
                .expect("closed family ownership");
            let row_scope = ownership.scope(self.graph, &row.scope)?;
            let row_reasons = row
                .reasons
                .iter()
                .map(|r| ownership.reason(r))
                .collect::<Result<Vec<_>, _>>()?;
            let row_counterexamples = if truth == Some(false) {
                let mut examples = Vec::new();
                for e in &row.evidence {
                    if matches!(
                        self.graph.get(*e)?.payload,
                        Some(Payload::Counterexample { .. })
                    ) {
                        examples.push(ownership.counterexample_with_operator(law, self.graph, *e)?);
                    }
                }
                examples
            } else {
                Vec::new()
            };
            let committed = ownership.scope(self.graph, &self.retained_scope)?;
            let committed_reasons = self.reasons[prefix_reasons.len()..]
                .iter()
                .map(|r| ownership.reason(r))
                .collect::<Result<Vec<_>, _>>()?;

            self.graph.discard_suffix(&row_prefix)?;
            self.retained_scope = prefix_scope.clone();
            self.reasons.clone_from(&prefix_reasons);
            progress.fold.retain_committed(committed, committed_reasons);
            progress.fold.consume(ClosedBody {
                truth,
                failed: false,
                pending: false,
                scope: row_scope,
                support: row_support,
                reasons: row_reasons,
                counterexamples: row_counterexamples,
            });
            if !self.environment.rollback_validation(&val_checkpoint)? {
                self.environment.validation_graph_session(self.graph, || {
                    if let Some(guard_source) = guard_source {
                        self.environment.validate_at(
                            self.graph,
                            self.graph.get(guard_source)?,
                            guard_source.0,
                        )?;
                    }
                    self.environment
                        .validate_at(self.graph, self.graph.get(product)?, product.0)
                })?;
                val_checkpoint = self
                    .environment
                    .validation_checkpoint(row_prefix.node_len())?;
            }
            self.tick(Checkpoint::FiniteIteration)?;
        }

        self.family_observe("family_aggregate", 0);
        self.tick(Checkpoint::FiniteIteration)?;
        let truth = progress.fold.truth(QuantKind::Forall, true, self.control)?;
        let mut closed = std::mem::take(&mut progress.fold).seal(truth);
        closed.scope.quantifiers.sort_by_key(|q| {
            plan.parameters
                .iter()
                .position(|p| p.span == q.occurrence && p.name == q.name && p.ty.erase() == q.ty)
                .unwrap_or(plan.parameters.len())
        });
        closed.reasons.sort_by_key(|r| r.sort_key());
        progress.closed_body = Some(closed);
        if truth == Some(true) {
            self.family_observe("family_exhaustion", 0);
            self.tick(Checkpoint::FiniteIteration)?;
        }
        let status = family_decision(truth);
        let mut closed = progress.closed_body.take().expect("sealed family root");
        if status != Decision::Refuted {
            closed.counterexamples.clear();
        }
        Ok(ClosedAnswer {
            id: self.request.id.clone(),
            status,
            value: None,
            applicability: "applicable",
            scope: closed.scope,
            reasons: closed.reasons,
            counterexamples: closed.counterexamples,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::closed_root_plan;
    use crate::observed::{
        data, delivery::evaluate_for_delivery, evaluate_observed_bytes, prepare_observed,
        result::Decision,
    };
    use archsig_common::{canonical::Json, control::Control};
    use archsig_input::{input::InputSources, result::Signal};
    use std::{cell::Cell, rc::Rc};

    fn fixture(extra_law: &str, archmap: &str) -> InputSources {
        let law = include_str!("../../../../../../tests/fixtures/counter.law")
            .replace("  view amount(s: State): Z = s.count;", extra_law);
        InputSources::from_bytes(
            vec![include_bytes!("../../../../../../tests/fixtures/counter.atoms.json").to_vec()],
            law.into_bytes(),
            archmap.as_bytes().to_vec(),
        )
    }

    fn resolve(value: &Json, nodes: &[Json]) -> Json {
        match value {
            Json::Obj(fields) if fields.len() == 1 && fields.contains_key("node") => {
                let Json::Str(id) = &fields["node"] else {
                    panic!("reference")
                };
                let index: usize = id.strip_prefix('n').unwrap().parse().unwrap();
                let Json::Obj(node) = &nodes[index] else {
                    panic!("node")
                };
                Json::Obj(
                    node.iter()
                        .filter(|(key, _)| key.as_str() != "id")
                        .map(|(key, value)| (key.clone(), resolve(value, nodes)))
                        .collect(),
                )
            }
            Json::Obj(fields) => Json::Obj(
                fields
                    .iter()
                    .map(|(key, value)| (key.clone(), resolve(value, nodes)))
                    .collect(),
            ),
            Json::Arr(values) => {
                Json::Arr(values.iter().map(|value| resolve(value, nodes)).collect())
            }
            Json::NodeReferences(values) => Json::Arr(
                values
                    .iter()
                    .map(|index| {
                        resolve(
                            &Json::obj([("node", Json::str(format!("n{index}")))]),
                            nodes,
                        )
                    })
                    .collect(),
            ),
            value => value.clone(),
        }
    }

    fn two_subject_archmap(second_count: Option<&str>) -> String {
        let second_atom = match second_count {
            Some(v) => format!(
                r#", {{"id": "count2", "subject": "s2", "field": "Counter.State.count", "value": "{v}", "origin": "model"}}"#
            ),
            None => String::new(),
        };
        format!(
            r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Counter", "version": "1", "digest": "sha256:388baddb5f87b80f4448ce9be21a4800c92a11001ab356936b14b6d5fb438a11"}}],
  "sources": [],
  "origins": [{{"id": "model", "mode": "specification", "method": "m", "locations": [], "note": "n"}}],
  "snapshots": [{{
    "id": "v", "origin": "model",
    "subjects": [
      {{"id": "s", "type": "Counter.State", "origin": "model"}},
      {{"id": "s2", "type": "Counter.State", "origin": "model"}}
    ],
    "atoms": [
      {{"id": "count", "subject": "s", "field": "Counter.State.count", "value": "2", "origin": "model"}}{second_atom}
    ]
  }}]
}}"#
        )
    }

    #[test]
    fn closed_family_delivery_matches_recorded_established_refuted_guarded_and_view_rules() {
        let extra = r#"
  view amount(s: State): Z = s.count;
  law required ok(s: State): CountCheck.amount(s) >= 2 and s.count <= 10;
  law required bad(s: State): s.count >= 5;
  law required guarded(s: State) when s.count > 2: s.count = 999;
"#;
        let map = two_subject_archmap(Some("3"));
        let control = Control::unlimited();
        for (ask, code) in [
            ("q=check(CountCheck.ok)", 0u8),
            ("q=check(CountCheck.bad)", 1u8),
            ("q=check(CountCheck.guarded)", 0u8),
        ] {
            let sources = fixture(extra, &map);
            let prepared = prepare_observed(sources.clone(), &[ask], &control).unwrap();
            let plan = closed_root_plan(&prepared, &control).unwrap();
            assert_eq!(plan.admitted, vec![true], "{ask} should be admitted");
            let delivered = evaluate_for_delivery(prepared, &control).unwrap();
            let raw = evaluate_observed_bytes(sources, &[ask], &control).unwrap();
            assert_eq!(
                raw.summary_wire(delivered.status(), code, &raw.issues_wire()),
                delivered.summary_wire(delivered.status(), code, &delivered.issues_wire()),
                "summary mismatch for {ask}"
            );
            let Json::Obj(ref expected) = raw.result_wire() else {
                panic!()
            };
            let Json::Obj(ref projected) = delivered.result_wire() else {
                panic!()
            };
            let (Json::Arr(exp_nodes), Json::Arr(proj_nodes)) =
                (&expected["nodes"], &projected["nodes"])
            else {
                panic!()
            };
            for field in ["answers", "issues"] {
                assert_eq!(
                    resolve(&expected[field], exp_nodes),
                    resolve(&projected[field], proj_nodes),
                    "{field} mismatch for {ask}"
                );
            }
        }
    }

    #[test]
    fn closed_family_delivery_falls_back_to_recorded_when_field_is_missing() {
        let sources = fixture(
            "  view amount(s: State): Z = s.count;\n  law required ok(s: State): s.count >= 0;",
            &two_subject_archmap(None),
        );
        let control = Control::unlimited();
        let prepared =
            prepare_observed(sources.clone(), &["q=check(CountCheck.ok)"], &control).unwrap();
        let plan = closed_root_plan(&prepared, &control).unwrap();
        assert_eq!(plan.admitted, vec![false]);
        let delivered = evaluate_for_delivery(prepared, &control).unwrap();
        assert_eq!(delivered.status(), "partial");
    }

    #[test]
    fn closed_family_delivery_bounds_graph_nodes_and_preserves_prefix_on_stop() {
        let extra =
            "  view amount(s: State): Z = s.count;\n  law required ok(s: State): s.count >= 0;";
        let map = two_subject_archmap(Some("3"));
        let control = Control::unlimited();
        let prepared =
            prepare_observed(fixture(extra, &map), &["q=check(CountCheck.ok)"], &control).unwrap();
        let plan = closed_root_plan(&prepared, &control).unwrap();
        assert_eq!(plan.admitted, vec![true]);
        let run = super::super::evaluate_closed_roots(prepared, &control, plan);
        assert_eq!(run.status, "complete");
        assert!(run.recorded_nodes.is_empty());

        let armed = Rc::new(Cell::new(false));
        let stop_calls_after = Rc::new(Cell::new(0usize));
        let trigger = armed.clone();
        let after = stop_calls_after.clone();
        let stop_control = Control::new(move |_| {
            if trigger.get() {
                after.set(after.get() + 1);
                Some(Signal::Term)
            } else {
                None
            }
        });
        let row_trigger = armed.clone();
        data::observe_iterations(move |_, _, phase, index| {
            if phase == "family_row" && index == 1 {
                row_trigger.set(true);
            }
        });
        let stopped = evaluate_for_delivery(
            prepare_observed(
                fixture(extra, &map),
                &["q=check(CountCheck.ok)"],
                &stop_control,
            )
            .unwrap(),
            &stop_control,
        );
        data::clear_iteration_observer();
        let stopped = stopped.unwrap();
        assert_eq!(stop_calls_after.get(), 1);
        assert_eq!(stopped.status(), "interrupted");
        assert!(!stopped.has_refuted_answer());
        let wire = stopped.summary_wire("interrupted", 64, &stopped.issues_wire());
        let Json::Obj(root) = &wire else { panic!() };
        let Json::Arr(answers) = &root["answers"] else {
            panic!()
        };
        let Json::Obj(ans) = &answers[0] else {
            panic!()
        };
        assert_eq!(ans["status"], Json::str(Decision::Undetermined.wire()));
    }
}
