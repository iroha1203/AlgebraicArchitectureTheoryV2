//! 宣言parameter族の再検証キャッシュ（族plan・列挙全域・実直積集合・whole集約）と健全性ガード。
use super::family::Plan;
use super::*;
use crate::observed::environment::state::ScopedReplace;
use archsig_common::types::Type;
use archsig_input::law::{ast::Role, model::Signature};

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

pub(super) struct FamilyEnumerationCache {
    pub(super) values: Vec<Scalar>,
    pub(super) scope: Scope,
    pub(super) support_facts: FlatFacts,
    pub(super) support: Support,
    pub(super) subject_keys: Option<HashSet<(String, String, String)>>,
}

fn build_subject_keys(values: &[Scalar]) -> Option<HashSet<(String, String, String)>> {
    let mut keys = HashSet::with_capacity(values.len());
    for v in values {
        let Scalar::Subject {
            snapshot,
            subject,
            entity,
        } = v
        else {
            return None;
        };
        keys.insert((snapshot.clone(), subject.clone(), entity.clone()));
    }
    Some(keys)
}

#[derive(Clone)]
pub(super) struct Aggregate {
    pub(super) rows: Vec<NodeRef>,
    pub(super) domain: NodeRef,
    pub(super) scope: Scope,
    pub(super) support: Support,
    pub(super) reasons: Vec<Reason>,
    pub(super) value: Option<bool>,
}

#[derive(Clone)]
pub(super) struct CachedFamilyInstance {
    pub(super) inputs: Rc<FrameInputs>,
    pub(super) source: NodeRef,
    pub(super) domain: NodeRef,
    pub(super) member: NodeRef,
    pub(super) unbound_spans: Vec<(usize, usize)>,
    pub(super) max_node: usize,
    pub(super) checked_root_count: usize,
}

impl Environment<'_> {
    pub(super) fn family_instance_cache_enabled(&self, graph: &Graph) -> bool {
        #[cfg(any(test, feature = "test-support"))]
        let skip_cache = self.control.has_probe();
        #[cfg(not(any(test, feature = "test-support")))]
        let skip_cache = false;
        !skip_cache
            && self.state.validation_graph.get() == Some(graph as *const Graph)
            && self.indexes.object_instance.is_none()
            && self.state.completion_values.borrow().is_empty()
            && self.state.universal_context.borrow().is_none()
            && self.state.primitive_reads.borrow().is_none()
            && self.state.missing_slot_reads.borrow().is_none()
    }

    pub(super) fn lookup_cached_family_instance(
        &self,
        graph: &Graph,
        index: usize,
        limit: usize,
    ) -> Result<Option<Rc<FrameInputs>>, ValidationFailure> {
        let cached = self
            .results
            .cache
            .borrow()
            .family_instances
            .get(&index)
            .filter(|c| limit >= c.max_node)
            .cloned();
        let Some(cached) = cached else {
            return Ok(None);
        };
        self.tick()?;
        if limit > cached.max_node {
            let candidates = self.instance_root_candidates(graph, index, limit)?;
            let mut seen_count = 0usize;
            for id in candidates {
                if seen_count >= cached.checked_root_count {
                    self.tick()?;
                    let node = graph.get(NodeRef(id))?;
                    let c = graph.context_at(id);
                    if c.instance == Some(index)
                        && c.frame.is_none()
                        && c.iteration.is_none()
                        && node.arguments == [cached.source, cached.domain, cached.member]
                        && matches!(
                            &node.rule,
                            Rule::Input { kind: "law", location: Location::Law { span } }
                                if cached.unbound_spans.contains(span)
                        )
                        && node.scalar_payload().is_some()
                    {
                        return Err(internal!("同じinstanceの元parameter値が重複").into());
                    }
                }
                seen_count += 1;
            }
            if let Some(entry) = self
                .results
                .cache
                .borrow_mut()
                .family_instances
                .get_mut(&index)
            {
                entry.max_node = limit;
                entry.checked_root_count = seen_count;
            }
        }
        Ok(Some(cached.inputs))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn store_cached_family_instance(
        &self,
        index: usize,
        inputs: &Rc<FrameInputs>,
        source: NodeRef,
        domain: NodeRef,
        member: NodeRef,
        plan: &Plan,
        limit: usize,
        checked_root_count: usize,
    ) {
        if !plan.dependent && plan.numeric.is_empty() {
            self.results.cache.borrow_mut().family_instances.insert(
                index,
                CachedFamilyInstance {
                    inputs: Rc::clone(inputs),
                    source,
                    domain,
                    member,
                    unbound_spans: plan.unbound.iter().map(|p| p.span).collect(),
                    max_node: limit,
                    checked_root_count,
                },
            );
        }
    }

    pub(in crate::observed) fn family_plan(
        &self,
        request: &Request,
    ) -> Result<Option<Rc<Plan>>, ValidationFailure> {
        #[cfg(any(test, feature = "test-support"))]
        let skip_cache = self.control.has_probe();
        #[cfg(not(any(test, feature = "test-support")))]
        let skip_cache = false;
        let use_cache = self.indexes.object_instance.is_none() && !skip_cache;
        if use_cache {
            if let Some((_, cached)) = self
                .results
                .cache
                .borrow()
                .family_plans
                .iter()
                .find(|(cached_request, _)| cached_request == request)
            {
                return Ok(cached.clone());
            }
        }
        let plan = self.family_plan_uncached(request)?.map(Rc::new);
        if use_cache {
            self.results
                .cache
                .borrow_mut()
                .family_plans
                .push((request.clone(), plan.clone()));
        }
        Ok(plan)
    }

    pub(super) fn family_values_cached(
        &self,
        ty: &Type,
    ) -> Result<Rc<FamilyEnumerationCache>, ValidationFailure> {
        #[cfg(any(test, feature = "test-support"))]
        let skip_cache = self.control.has_probe();
        #[cfg(not(any(test, feature = "test-support")))]
        let skip_cache = false;
        // restrict_object_domain の completion_values 条件分岐と field 読取り記録に影響するため、
        // 補完・読取り記録・object_instance のいずれも持たない状態でのみキャッシュを使う。
        let use_cache = !skip_cache
            && self.state.completion_values.borrow().is_empty()
            && self.state.primitive_reads.borrow().is_none()
            && self.state.missing_slot_reads.borrow().is_none()
            && self.indexes.object_instance.is_none();
        let key = (self.state.architecture_ref(), ty.wire().canonical());
        if use_cache
            && let Some(cached) = self.results.cache.borrow().family_values.get(&key).cloned()
        {
            return Ok(cached);
        }
        let enumeration = self.family_values(ty, &mut |_, _| {})?;
        let subject_keys = build_subject_keys(&enumeration.values);
        let support_facts = FlatFacts::from(enumeration.support);
        let support = Support::from(support_facts.clone());
        let cached = Rc::new(FamilyEnumerationCache {
            values: enumeration.values,
            scope: enumeration.scope,
            support_facts,
            support,
            subject_keys,
        });
        if use_cache {
            self.results
                .cache
                .borrow_mut()
                .family_values
                .insert(key, Rc::clone(&cached));
        }
        Ok(cached)
    }

    pub(super) fn cached_contains(
        cached: &FamilyEnumerationCache,
        value: &Scalar,
        control: &Control,
    ) -> Result<bool, ValidationFailure> {
        if let (
            Some(keys),
            Scalar::Subject {
                snapshot,
                subject,
                entity,
            },
        ) = (&cached.subject_keys, value)
        {
            return Ok(keys.contains(&(snapshot.clone(), subject.clone(), entity.clone())));
        }
        data::contains(&cached.values, value, control)
    }

    pub(super) fn finish_family_scalar_check(
        &self,
        node: &Node,
        value: &Scalar,
        expected_values: &[Scalar],
        scope: &Scope,
        expected_support: &Support,
    ) -> Result<bool, ValidationFailure> {
        data::check(value, self.indexes.inputs.law(), &self.control)?;
        let support_ok = node
            .support
            .same_recipe_checked(expected_support, &self.control)?
            || node.support.matches_flat(
                expected_support.to_flat_facts(&self.control)?.as_slice(),
                &self.control,
            )?;
        if node.ty != NodeType::Value(value.ty())
            || !data::contains(expected_values, value, &self.control)?
            || node.scope != *scope
            || !support_ok
            || !node.evidence.is_empty()
            || !node.reasons.is_empty()
            || node.judgment.is_some()
        {
            return Err(internal!("族memberの元型/値/Scope/支持が違う").into());
        }
        Ok(true)
    }

    pub(super) fn family_domain_element_set(
        &self,
        graph: &Graph,
        domain: NodeRef,
    ) -> Result<Rc<HashSet<NodeRef>>, ValidationFailure> {
        #[cfg(any(test, feature = "test-support"))]
        let skip_cache = self.control.has_probe();
        #[cfg(not(any(test, feature = "test-support")))]
        let skip_cache = false;
        let use_cache = !skip_cache && self.state.validation_graph.get() == Some(graph as *const Graph);
        if use_cache
            && let Some(cached) = self
                .results
                .cache
                .borrow()
                .family_domain_elements
                .get(&domain)
                .cloned()
        {
            return Ok(cached);
        }
        let Some(Payload::Domain { elements, .. }) = &graph.get(domain)?.payload else {
            return Err(internal!("instanceの実直積がない").into());
        };
        let set: Rc<HashSet<NodeRef>> = Rc::new(elements.iter().copied().collect());
        if use_cache {
            self.results
                .cache
                .borrow_mut()
                .family_domain_elements
                .insert(domain, Rc::clone(&set));
        }
        Ok(set)
    }

    pub(super) fn family_aggregate_by_ref(
        &self,
        graph: &Graph,
        instance: NodeRef,
    ) -> Result<Rc<Aggregate>, ValidationFailure> {
        #[cfg(any(test, feature = "test-support"))]
        let skip_cache = self.control.has_probe();
        #[cfg(not(any(test, feature = "test-support")))]
        let skip_cache = false;
        let use_cache = !skip_cache
            && self.state.validation_graph.get() == Some(graph as *const Graph)
            && self.state.completion_values.borrow().is_empty();
        if use_cache
            && let Some(cached) = self
                .results
                .cache
                .borrow()
                .family_aggregates
                .get(&instance)
                .cloned()
        {
            return Ok(cached);
        }
        let agg = Rc::new(self.family_aggregate(graph, graph.get(instance)?)?);
        if use_cache {
            self.results
                .cache
                .borrow_mut()
                .family_aggregates
                .insert(instance, Rc::clone(&agg));
        }
        Ok(agg)
    }

    pub(super) fn family_aggregate(
        &self,
        graph: &Graph,
        template: &Node,
    ) -> Result<Aggregate, ValidationFailure> {
        let Some(Payload::LawInstance {
            name,
            role,
            bindings,
            guard,
            body,
            occurrence,
        }) = &template.payload
        else {
            return Err(internal!("族LawInstanceがない").into());
        };
        let (request, plan) = self.family_request(graph, *body)?;
        let d = &self.indexes.inputs.law().declarations()[request
            .declaration()
            .ok_or(internal!("元要求に宣言がない"))?];
        let Signature::Law {
            role: expected_role,
            ..
        } = &d.signature
        else {
            unreachable!()
        };
        if name != &d.name
            || occurrence != &(Location::Law { span: d.span })
            || *role
                != match expected_role {
                    Role::Required => "required",
                    Role::Optional => "optional",
                }
            || bindings != self.expression_bindings(graph, *body)?
            || template.arguments.first() != Some(body)
        {
            return Err(internal!("whole LawInstanceの元宣言/固定bindingが違う").into());
        }
        self.validate_at(graph, graph.get(*body)?, body.0)?;
        let offset = 1 + usize::from(guard.is_some());
        match (guard, plan.guard) {
            (Some(g), Some(id)) => {
                self.source_matches(graph, *g, id)?;
                self.validate_at(graph, graph.get(*g)?, g.0)?;
                if template.arguments.get(1) != Some(g)
                    || self.expression_bindings(graph, *g)? != bindings
                {
                    return Err(internal!("whole guardの元自由parameterが違う").into());
                }
            }
            (None, None) => {}
            _ => return Err(internal!("whole guardが元Lawと違う").into()),
        }
        let domain = *template
            .arguments
            .get(offset)
            .ok_or(internal!("wholeに実直積域がない"))?;
        let (source, domains, actual_plan) = self.family_domain_parts(graph, domain)?;
        if source != *body || actual_plan.unbound != plan.unbound {
            return Err(internal!("whole直積が別の族Source").into());
        }
        let Some(Payload::Domain { elements, .. }) = &graph.get(domain)?.payload else {
            return Err(internal!("wholeの有限直積がない").into());
        };
        let count = elements.len();
        let concrete = template
            .arguments
            .get(offset + 1..offset + 1 + count)
            .ok_or(internal!("wholeに実row LawInstanceがない"))?;
        let rows = template.arguments[offset + 1 + count..].to_vec();
        let mut concrete_seen = HashSet::with_capacity(concrete.len());
        let mut concrete_by_context = HashMap::with_capacity(concrete.len());
        for &r in concrete {
            if !concrete_seen.insert(r) {
                return Err(internal!("wholeの実直積coverage件数が違う").into());
            }
            concrete_by_context
                .entry(graph.context_at(r.0))
                .or_insert_with(Vec::new)
                .push(r);
        }
        if rows.len() != count {
            return Err(internal!("wholeの実直積coverage件数が違う").into());
        }
        let element_set = self.family_domain_element_set(graph, domain)?;
        let mut scope = self.family_domains(graph, *body, &domains, &plan)?;
        let mut row_supports = Vec::with_capacity(1 + rows.len());
        row_supports.push(graph.get(domain)?.support.clone());
        let mut reasons = Vec::new();
        let mut seen = HashSet::with_capacity(rows.len());
        let mut value = Some(true);
        for (row_index, &row) in rows.iter().enumerate() {
            self.tick()?;
            let context = graph.context_at(row.0);
            let index = context
                .instance
                .ok_or(internal!("whole rowにinstanceがない"))?;
            let record = graph
                .instances
                .get(index)
                .ok_or(internal!("whole rowの実instanceがない"))?;
            if context.frame.is_some()
                || context.iteration.is_some()
                || context.request != graph.context_at(body.0).request
                || record.source != *body
                || record.domain != domain
                || !element_set.contains(&record.member)
                || !seen.insert(record.member)
                || (plan.dependent && elements.get(row_index) != Some(&record.member))
            {
                return Err(internal!("wholeに別instance/欠落/重複rowがある").into());
            }
            #[cfg(test)]
            data::observe_actual(
                d.span,
                self.current_context(graph),
                "family_recheck",
                seen.len() - 1,
            );
            self.tick()?;
            self.recheck_evaluation(graph, row)?;
            let (_, bs, v) = self.evaluation(graph, row)?;
            let candidates = concrete_by_context
                .get(&context)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            if candidates.len() != 1 {
                return Err(internal!("whole実rowとLawInstanceが一対一でない").into());
            }
            let concrete_instance = candidates[0];
            if plan.dependent && concrete.get(row_index) != Some(&concrete_instance) {
                return Err(internal!("依存wholeの実row LawInstance順が元域と違う").into());
            }
            self.validate_at(graph, graph.get(concrete_instance)?, concrete_instance.0)?;
            let Some(Payload::LawInstance {
                bindings: actual, ..
            }) = &graph.get(concrete_instance)?.payload
            else {
                return Err(internal!("whole実rowがLawInstanceでない").into());
            };
            if actual != bs {
                return Err(internal!("whole実rowとLawInstanceのbindingsが違う").into());
            }
            let previous = self.state.context.scoped(Some(context));
            let connection = (|| -> Result<(), ValidationFailure> {
                if !plan.numeric.is_empty() {
                    // 数値rowのLawInstanceは、専用wholeを先行辺として検査済み。
                    // 通常のbody Evaluation/guard wrapperへ読み替えない。
                    if graph.get(concrete_instance)?.arguments.first() != Some(&row)
                        || !self.universal_owned_evaluation(graph, row)?
                    {
                        return Err(internal!("有限族の数値rowが当該全域wholeに接続しない").into());
                    }
                } else if self
                    .family_skipped(graph, graph.get(concrete_instance)?)?
                    .is_some()
                {
                    if graph.get(row)?.arguments.first() != Some(&concrete_instance) {
                        return Err(internal!("非適用rowが別LawInstanceに属す").into());
                    }
                } else {
                    self.instance_evaluation(graph, concrete_instance, row)?;
                }
                Ok(())
            })();
            previous.restore();
            connection?;
            let previous = self.state.context.scoped(Some(context));
            let inputs = self.family_instance_inputs_shared(graph, index)?;
            previous.restore();
            if inputs.0 != *bs {
                return Err(internal!("whole row bindingsが元実直積と違う").into());
            }
            let b = graph.boolean(v)?;
            if b == Some(false) {
                value = Some(false);
            } else if b.is_none() && value != Some(false) {
                value = None;
            }
            let row_node = graph.get(row)?;
            scope.merge(&row_node.scope);
            row_supports.push(row_node.support.clone());
            reasons.extend(row_node.reasons.iter().cloned());
        }
        let support = Support::sum(vec![], row_supports);

        sort_reasons(&mut reasons);
        self.family_order_scope(&plan, &mut scope)?;
        Ok(Aggregate {
            rows,
            domain,
            scope,
            support,
            reasons,
            value,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_common::control::quiet;

    #[allow(dead_code)]
    mod fixture {
        include!("../../../../../tests/common/primitive_valuation_data.rs");
    }

    fn slot_fact() -> Fact {
        Fact::from(archsig_input::archmap::FactData {
            snapshot: "v".into(),
            subject: "p".into(),
            field: Some("Pattern.Part.quantity".into()),
            atom: None,
        })
    }

    fn bool_node(value: bool) -> Node {
        Node {
            ty: NodeType::Value(Type::Bool),
            payload: Some(Payload::scalar(Scalar::Bool(value))),
            rule: Rule::Construction("literal"),
            arguments: vec![],
            support: vec![].into(),
            evidence: vec![],
            judgment: None,
            scope: Scope::default(),
            reasons: vec![],
        }
    }

    fn domain_node(elements: Vec<NodeRef>) -> Node {
        Node {
            ty: NodeType::Domain,
            payload: Some(Payload::Domain {
                ty: Type::Bool,
                elements: elements.clone(),
            }),
            rule: Rule::Construction("domain"),
            arguments: elements,
            support: vec![].into(),
            evidence: vec![],
            judgment: None,
            scope: Scope::default(),
            reasons: vec![],
        }
    }

    #[test]
    fn family_values_cached_skips_when_completion_or_reads_active() {
        let control = quiet();
        let inputs = fixture::inputs();
        let env = Environment::new(&inputs, &control).unwrap();

        let key = (None, Type::Bool.wire().canonical());
        let empty_cache = Rc::new(FamilyEnumerationCache {
            values: vec![],
            scope: Scope::default(),
            support_facts: FlatFacts::default(),
            support: Support::default(),
            subject_keys: None,
        });
        env.results
            .cache
            .borrow_mut()
            .family_values
            .insert(key.clone(), empty_cache);

        // clean state uses cached entry (here empty placeholder)
        assert!(env.family_values_cached(&Type::Bool).unwrap().values.is_empty());

        // active completion_values must bypass cache read/write
        {
            let _comp = env.state.completion_values.scoped(vec![(
                slot_fact(),
                NodeRef(0),
                Scalar::Bool(true),
            )]);
            assert_eq!(env.family_values_cached(&Type::Bool).unwrap().values.len(), 2);
        }
        // cache must remain untouched when bypassed
        assert!(
            env.results.cache.borrow().family_values[&key]
                .values
                .is_empty()
        );

        // active primitive_reads must bypass cache
        {
            let _reads = env.state.primitive_reads.scoped(Some(BTreeSet::new()));
            assert_eq!(env.family_values_cached(&Type::Bool).unwrap().values.len(), 2);
        }
        assert!(
            env.results.cache.borrow().family_values[&key]
                .values
                .is_empty()
        );

        // active missing_slot_reads must bypass cache
        {
            let _missing = env.state.missing_slot_reads.scoped(Some(BTreeSet::new()));
            assert_eq!(env.family_values_cached(&Type::Bool).unwrap().values.len(), 2);
        }
        assert!(
            env.results.cache.borrow().family_values[&key]
                .values
                .is_empty()
        );
    }

    #[test]
    fn family_domain_and_aggregate_caches_require_matching_validation_graph() {
        let control = quiet();
        let inputs = fixture::inputs();
        let env = Environment::new(&inputs, &control).unwrap();

        let mut g1 = Graph::new(&control);
        g1.push(bool_node(false)).unwrap();
        g1.push(bool_node(true)).unwrap();
        let dom1 = g1.push(domain_node(vec![NodeRef(0)])).unwrap();

        let mut g2 = Graph::new(&control);
        g2.push(bool_node(false)).unwrap();
        g2.push(bool_node(true)).unwrap();
        let dom2 = g2.push(domain_node(vec![NodeRef(1)])).unwrap();
        assert_eq!(dom1, dom2);

        env.validation_graph_session(&g1, || {
            let s1 = env.family_domain_element_set(&g1, dom1)?;
            assert_eq!(*s1, HashSet::from([NodeRef(0)]));

            // Different Graph sharing same NodeRef must NOT hit g1's cached elements or overwrite it
            let s2 = env.family_domain_element_set(&g2, dom2)?;
            assert_eq!(*s2, HashSet::from([NodeRef(1)]));
            assert_eq!(
                *env.family_domain_element_set(&g1, dom1)?,
                HashSet::from([NodeRef(0)])
            );

            // Inject dummy aggregate for dom1 to test graph & completion_values guards
            let dummy = Rc::new(Aggregate {
                rows: vec![],
                domain: dom1,
                scope: Scope::default(),
                support: Support::default(),
                reasons: vec![],
                value: Some(true),
            });
            env.results
                .cache
                .borrow_mut()
                .family_aggregates
                .insert(dom1, dummy);

            // Matching g1 + empty completion_values hits cache
            assert!(env.family_aggregate_by_ref(&g1, dom1)?.value == Some(true));

            // Mismatched g2 must bypass cache and fail on non-LawInstance domain node
            assert!(env.family_aggregate_by_ref(&g2, dom2).is_err());

            // Matching g1 with non-empty completion_values must also bypass cache
            let _comp = env.state.completion_values.scoped(vec![(
                slot_fact(),
                dom1,
                Scalar::Bool(true),
            )]);
            assert!(env.family_aggregate_by_ref(&g1, dom1).is_err());
            Ok(())
        })
        .unwrap();
    }
}
