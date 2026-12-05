//! 対象から生成した参照域を、同じ型付き評価・再検査の環境へ渡す。
use super::{result::*, *};
use crate::construction::{
    ConstructionFailure,
    maps::ObjectIdentity,
    readings::{InstanceApplication, MembershipCondition, ObjectInstance, ObjectReadingInstances},
};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::types::Type;
use archsig_input::archmap::Fact as FactPointer;
use archsig_input::input::CheckedInputs;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ObjectContext {
    pub domain: ObjectDomain,
    pub instance: ObjectInstance,
    pub values: Option<std::sync::Arc<super::object_view_family::FiniteViewAssignment>>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ObjectDomain {
    pub identity: ObjectIdentity,
    local_types: BTreeSet<String>,
    known: Vec<FactPointer>,
    conditional: Vec<(String, FactPointer, FactPointer)>,
}
impl ObjectDomain {
    pub(super) fn from_readings(
        inputs: &CheckedInputs,
        readings: &ObjectReadingInstances,
        object: usize,
        control: &Control,
    ) -> Result<Self, ValidationFailure> {
        let selected = readings
            .objects()
            .get(object)
            .ok_or(internal!("対象の添字がない"))?;
        let c = readings.construction();
        let base = selected.identity().subject() == c.root();
        let mut known = Vec::new();
        if base {
            for fact in c.local_domain().known() {
                control.checkpoint(Checkpoint::ObjectEvaluation)?;
                known.push(fact.clone());
            }
        } else {
            known.push(selected.identity().subject().clone());
        }
        let mut local_types = BTreeSet::new();
        for ty in readings.local_types() {
            control.checkpoint(Checkpoint::ObjectEvaluation)?;
            local_types.insert(ty.clone());
        }
        let mut conditional = Vec::new();
        if base {
            for member in c.local_domain().conditional() {
                control.checkpoint(Checkpoint::ObjectEvaluation)?;
                let ty = inputs
                    .archmap()
                    .snapshots()
                    .iter()
                    .find(|s| s.id == member.subject().snapshot)
                    .and_then(|s| s.subjects.iter().find(|s| s.id == member.subject().subject))
                    .ok_or(internal!("条件付きsubjectがない"))?
                    .ty
                    .clone();
                conditional.push((
                    ty.into(),
                    member.subject().clone(),
                    member.owner_slot().clone(),
                ));
            }
        }
        Ok(Self {
            identity: selected.identity().clone(),
            local_types,
            known,
            conditional,
        })
    }
    pub(super) fn is_local(&self, ty: &Type) -> bool {
        matches!(ty, Type::Ref(entity) | Type::Owned(entity, _) if self.local_types.contains(entity))
    }

    pub(super) fn membership_subject(&self, subject: &archsig_input::archmap::Subject) -> bool {
        self.local_types.contains(subject.ty.as_str())
            && (self.identity.subject() == self.identity.root()
                || (subject.snapshot == self.identity.subject().snapshot
                    && subject.id == self.identity.subject().subject))
    }
    pub(super) fn conditional_positions(
        &self,
        ty: &Type,
        control: &Control,
    ) -> Result<Vec<Fact>, ValidationFailure> {
        let (Type::Ref(entity) | Type::Owned(entity, _)) = ty else {
            return Ok(vec![]);
        };
        let mut positions = vec![];
        if self.local_types.contains(entity) {
            for (actual, _, slot) in &self.conditional {
                control.checkpoint(Checkpoint::ObjectEvaluation)?;
                if actual == entity {
                    positions.push(slot.clone());
                }
            }
        }
        Ok(positions)
    }
    /// 直接の参照binderだけを対象域へ制限する。複合値域の参照leafは全型域のまま。
    pub(super) fn restrict(
        &self,
        ty: &Type,
        values: &mut Option<Vec<Scalar>>,
        missing: &mut Vec<Fact>,
        support: &mut Vec<Fact>,
        scope: &mut Scope,
        control: &Control,
        completions: &[(Fact, NodeRef, Scalar)],
        assignments: Option<&BTreeMap<Fact, Scalar>>,
    ) -> Result<(), ValidationFailure> {
        let (Type::Ref(entity) | Type::Owned(entity, _)) = ty else {
            return Ok(());
        };
        if !self.local_types.contains(entity) {
            return Ok(());
        }
        control.checkpoint(Checkpoint::ObjectEvaluation)?;
        let mut allowed = self.known.clone();
        for (actual, subject, slot) in &self.conditional {
            control.checkpoint(Checkpoint::ObjectEvaluation)?;
            if actual != entity {
                continue;
            }
            let assigned = assignments.and_then(|values| values.get(slot));
            let completed = completions
                .iter()
                .find(|(f, _, _)| f == slot)
                .map(|(_, _, v)| v);
            if let Some(value) = assigned.or(completed) {
                if assigned.is_some() {
                    scope.assignments = true;
                    support.push(slot.clone());
                } else {
                    scope.completions = true;
                }
                let Scalar::Subject {
                    snapshot,
                    subject: owner,
                    ..
                } = value
                else {
                    return Err(internal!("補完したownerが参照でない").into());
                };
                let root = self.identity.root();
                if snapshot == &root.snapshot && owner == &root.subject {
                    allowed.push(subject.clone());
                }
            } else {
                missing.push(slot.clone());
            }
        }
        // 所属を問う元slotも、選択部分対象の外ならこの量化の欠測ではない。
        missing.retain(|f| {
            self.known
                .iter()
                .any(|p| p.snapshot == f.snapshot && p.subject == f.subject)
                || self
                    .conditional
                    .iter()
                    .any(|(_, p, _)| p.snapshot == f.snapshot && p.subject == f.subject)
        });
        if let Some(values) = values {
            let mut restricted = Vec::new();
            for value in values.drain(..) {
                control.checkpoint(Checkpoint::ObjectEvaluation)?;
                let Scalar::Subject {
                    snapshot,
                    subject,
                    entity: actual,
                } = &value
                else {
                    return Err(internal!("対象量化の元が参照でない").into());
                };
                if actual != entity {
                    return Err(internal!("対象量化の元型が違う").into());
                }
                if allowed
                    .iter()
                    .any(|p| &p.snapshot == snapshot && &p.subject == subject)
                {
                    restricted.push(value);
                }
            }
            *values = restricted;
        }
        missing.sort();
        missing.dedup();
        if !missing.is_empty() {
            *values = None;
            scope.completions = true;
        }
        scope.readings.insert(self.identity.reading().into());
        for fact in &allowed {
            control.checkpoint(Checkpoint::ObjectEvaluation)?;
            scope.snapshots.insert(fact.snapshot.clone());
            support.push(fact.clone());
        }
        support.sort();
        support.dedup();
        control.checkpoint(Checkpoint::ObjectEvaluation)?;
        Ok(())
    }
}

#[derive(Debug)]
pub enum ObjectEvaluationFailure {
    Construction(ConstructionFailure),
    FiniteView {
        cause: Box<ObjectEvaluationFailure>,
        partial: Box<super::object_view_family::FiniteObjectView>,
    },
    Evaluation(Box<EvaluationFailure>),
    /// 通常のview要求が全束縛を要することを、入力不正や数学的未決へ読み替えない。
    NotImplemented {
        object: ObjectIdentity,
        instance: ObjectInstance,
    },
}
impl ObjectEvaluationFailure {
    #[track_caller]
    pub(crate) fn internal_context(
        &self,
        message: String,
    ) -> archsig_common::internal::InternalError {
        match self {
            Self::Construction(cause) => cause.internal_context(message),
            Self::FiniteView { cause, .. } => cause.internal_context(message),
            _ => internal!(message),
        }
    }
}
impl From<ConstructionFailure> for ObjectEvaluationFailure {
    fn from(f: ConstructionFailure) -> Self {
        Self::Construction(f)
    }
}
#[derive(Debug)]
pub enum ObjectEvaluationOutcome {
    NotApplicable,
    Conditional(Vec<MembershipCondition>),
    Evaluated(Box<ObservedEvaluation>),
    FiniteView(Box<super::object_view_family::FiniteObjectView>),
}
/// 適用状態と、その対象の元宣言・束縛・型付き評価。全域延長の成立とは区別する。
#[derive(Debug)]
pub struct ObjectEvaluation {
    readings: Arc<ObjectReadingInstances>,
    object: usize,
    instance: usize,
    outcome: ObjectEvaluationOutcome,
}
impl ObjectEvaluation {
    pub(super) fn same_origin(&self, other: &Self) -> bool {
        self.readings == other.readings
            && self.object == other.object
            && self.instance == other.instance
    }
    pub fn readings(&self) -> &ObjectReadingInstances {
        &self.readings
    }
    pub fn object(&self) -> &ObjectIdentity {
        self.readings.objects()[self.object].identity()
    }
    pub fn instance(&self) -> &ObjectInstance {
        &self.readings.instances()[self.instance]
    }
    pub fn outcome(&self) -> &ObjectEvaluationOutcome {
        &self.outcome
    }
    #[cfg(test)]
    pub(super) fn outcome_mut_for_test(&mut self) -> &mut ObjectEvaluationOutcome {
        &mut self.outcome
    }
}

/// 一つの不変なArchitecture/readingsに属する元Lawの評価。外部の再検査はこの表を使わない。
pub(crate) struct LawEvaluationCache {
    inputs: Arc<CheckedInputs>,
    readings: Arc<ObjectReadingInstances>,
    values: std::sync::Mutex<BTreeMap<(usize, usize), Arc<ObjectEvaluation>>>,
}
impl std::fmt::Debug for LawEvaluationCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let len = self.values.lock().map(|g| g.len()).unwrap_or(0);
        f.debug_struct("LawEvaluationCache")
            .field("entries", &len)
            .finish_non_exhaustive()
    }
}
impl LawEvaluationCache {
    pub(crate) fn new(inputs: Arc<CheckedInputs>, readings: Arc<ObjectReadingInstances>) -> Self {
        Self {
            inputs,
            readings,
            values: Default::default(),
        }
    }
    pub(crate) fn readings(&self) -> &Arc<ObjectReadingInstances> {
        &self.readings
    }
    pub(crate) fn evaluate(
        &self,
        object: usize,
        instance: usize,
        c: &Control,
    ) -> Result<Arc<ObjectEvaluation>, ObjectEvaluationFailure> {
        c.checkpoint(Checkpoint::ObjectEvaluation)
            .map_err(ConstructionFailure::from)?;
        if self
            .readings
            .instances()
            .get(instance)
            .is_none_or(|i| i.declaration().kind != "law")
        {
            return Err(ConstructionFailure::InvalidSelection(
                "共有元評価はLaw instanceを要求する".into(),
            )
            .into());
        }
        if let Some(value) = self
            .values
            .lock()
            .expect("law evaluation cache lock")
            .get(&(object, instance))
            .cloned()
        {
            return Ok(value);
        }
        let value = Arc::new(evaluate_object_instance_checked(
            self.inputs.clone(),
            self.readings.clone(),
            object,
            instance,
            c,
        )?);
        if c.stop_reason().is_none()
            && !matches!(value.outcome(), ObjectEvaluationOutcome::Evaluated(e) if e.status() == "error")
        {
            self.values
                .lock()
                .expect("law evaluation cache lock")
                .insert((object, instance), value.clone());
        }
        Ok(value)
    }
}
pub fn evaluate_object_instance(
    inputs: Arc<CheckedInputs>,
    readings: &ObjectReadingInstances,
    object: usize,
    instance: usize,
    control: &Control,
) -> Result<ObjectEvaluation, ObjectEvaluationFailure> {
    control
        .checkpoint(Checkpoint::ObjectEvaluation)
        .map_err(ConstructionFailure::from)?;
    readings.recheck(&inputs, control)?;
    evaluate_object_instance_checked(
        inputs,
        Arc::new(readings.clone()),
        object,
        instance,
        control,
    )
}
/// 不変な現在入力に対して構成/照合済みのreadingsを共有する。
pub(crate) fn evaluate_object_instance_checked(
    inputs: Arc<CheckedInputs>,
    readings: Arc<ObjectReadingInstances>,
    object: usize,
    instance: usize,
    control: &Control,
) -> Result<ObjectEvaluation, ObjectEvaluationFailure> {
    control
        .checkpoint(Checkpoint::ObjectEvaluation)
        .map_err(ConstructionFailure::from)?;
    let _selected = readings
        .objects()
        .get(object)
        .ok_or_else(|| ConstructionFailure::InvalidSelection("対象の添字がない".into()))?;
    let row = readings
        .instances()
        .get(instance)
        .ok_or_else(|| ConstructionFailure::InvalidSelection("instanceの添字がない".into()))?;
    let application = row
        .applications()
        .get(object)
        .ok_or_else(|| ConstructionFailure::Inconsistent(internal!("対象別適用の行がない")))?;
    let outcome = match application {
        InstanceApplication::NotApplicable => ObjectEvaluationOutcome::NotApplicable,
        InstanceApplication::Applicable { conditions } if !conditions.is_empty() => {
            ObjectEvaluationOutcome::Conditional(conditions.clone())
        }
        InstanceApplication::Applicable { .. } => {
            if row.declaration().kind == "view" && !row.parameters().is_empty() {
                let family = super::object_view_family::evaluate_finite_view(
                    inputs, &readings, object, instance, control,
                )?;
                return Ok(ObjectEvaluation {
                    readings: readings.clone(),
                    object,
                    instance,
                    outcome: ObjectEvaluationOutcome::FiniteView(Box::new(family)),
                });
            }
            let kind = match row.declaration().kind {
                "view" => "evaluate",
                "law" => "check",
                _ => {
                    return Err(ConstructionFailure::Inconsistent(internal!(
                        "対象読取りがLaw/viewでない"
                    ))
                    .into());
                }
            };
            let mut text = format!("readingResult={kind}({}", row.declaration().name);
            for binding in row.bindings() {
                control
                    .checkpoint(Checkpoint::ObjectEvaluation)
                    .map_err(ConstructionFailure::from)?;
                text.push_str(&format!(
                    ",bind.{}=@{}/{}",
                    binding.parameter().name,
                    binding.subject().snapshot,
                    binding.subject().subject
                ));
            }
            text.push(')');
            let mut prepared = prepare_shared_observed(inputs, &[&text], control).map_err(|f| {
                ObjectEvaluationFailure::Evaluation(Box::new(EvaluationFailure::Prepare(f)))
            })?;
            prepared.object = Some(ObjectContext {
                domain: ObjectDomain::from_readings(&prepared.inputs, &readings, object, control)
                    .map_err(|f| match f {
                    ValidationFailure::Stop(s) => ConstructionFailure::Stopped(s),
                    other => ConstructionFailure::Inconsistent(
                        other.internal_context(format!("{other:?}")),
                    ),
                })?,
                instance: row.clone(),
                values: None,
            });
            ObjectEvaluationOutcome::Evaluated(Box::new(
                evaluate_observed(prepared, control)
                    .map_err(|f| ObjectEvaluationFailure::Evaluation(Box::new(f)))?,
            ))
        }
    };
    Ok(ObjectEvaluation {
        readings: readings.clone(),
        object,
        instance,
        outcome,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::construction::{construct, readings::object_reading_instances};
    use archsig_common::control::quiet;
    fn example(object: &str) -> ObservedEvaluation {
        let d = include_bytes!("../../../../tests/fixtures/object-instances.atoms.json");
        let l = include_str!("../../../../tests/fixtures/object-evaluation.law");
        let a = include_str!("../../../../tests/fixtures/object-instances.archmap.json");
        let defs = archsig_input::definition::check_definitions(&[("definition0", d)]).unwrap();
        let digest = &defs.vocabularies()["Instances"].digest;
        let inputs = Arc::new(
            archsig_input::input::check_inputs(
                archsig_input::input::InputSources::from_bytes(
                    vec![d.to_vec()],
                    l.replace("@INSTANCES_DIGEST@", digest).into_bytes(),
                    a.replace("@INSTANCES_DIGEST@", digest).into_bytes(),
                ),
                &quiet(),
            )
            .unwrap(),
        );
        let c = construct(&inputs, "Selected", "v", "A", &quiet()).unwrap();
        let plan = object_reading_instances(&inputs, &c, &quiet()).unwrap();
        let o = plan
            .objects()
            .iter()
            .position(|o| o.identity().subject().subject == object)
            .unwrap();
        let r = plan
            .instances()
            .iter()
            .position(|r| {
                r.declaration().name == "Selected.same" && r.bindings()[0].subject().subject == "p"
            })
            .unwrap();
        let result = evaluate_object_instance(inputs, &plan, o, r, &quiet()).unwrap();
        let ObjectEvaluationOutcome::Evaluated(result) = result.outcome else {
            panic!("評価対象")
        };
        *result
    }
    fn replay(result: &ObservedEvaluation, nodes: &[Node]) -> Result<(), ValidationFailure> {
        let control = quiet();
        let environment = environment::Environment::with_prepared(result.prepared(), &control)?;
        let mut graph = Graph::new(&control);
        graph.requests = result.prepared().requests().requests().to_vec().into();
        graph.checked_answers = result.answers.iter().cloned().enumerate().collect();
        graph.frames = result.frames.clone();
        graph.iterations = result.iterations.clone();
        graph.instances = result.instances.clone();
        graph.cases = result.cases.clone();
        graph.universal_witnesses = result.universal_witnesses.clone();
        for (index, node) in nodes.iter().enumerate() {
            graph.active = result.contexts[index];
            environment.validate(&graph, node)?;
            graph.push(node.clone())?;
        }
        for (request, answer) in graph.requests.iter().zip(&result.answers) {
            environment.validate_answer(&graph, request, answer)?;
        }
        Ok(())
    }
    #[test]
    fn object_domains_values_support_and_foreign_object_producers_are_independently_rechecked() {
        let mut result = example("p");
        replay(&result, &result.nodes).unwrap();
        let domain = result
            .nodes
            .iter()
            .position(|n| matches!(n.payload, Some(Payload::Domain { .. })))
            .unwrap();
        let value = result.answers[0].outputs["value"].0;
        for mutation in 0..6 {
            let mut nodes = result.nodes.clone();
            match mutation {
                0 => {
                    let Some(Payload::Domain { elements, .. }) = &mut nodes[domain].payload else {
                        unreachable!()
                    };
                    elements.clear();
                    nodes[domain].arguments.truncate(1);
                }
                1 => nodes[value].payload = Some(Payload::scalar(Scalar::Bool(false))),
                2 => {
                    nodes[domain].support.materialize_mut_for_test().clear();
                }
                3 => {
                    nodes[domain].scope.readings.insert("Foreign".into());
                }
                4 => {
                    let Some(Payload::Domain { elements, .. }) = &mut nodes[domain].payload else {
                        unreachable!()
                    };
                    let first = elements[0];
                    elements.push(first);
                    nodes[domain].arguments.push(first);
                }
                _ => {
                    let before = nodes[domain].support.materialize_for_test().len();
                    nodes[domain]
                        .support
                        .materialize_mut_for_test()
                        .retain(|fact| fact.atom.as_deref() != Some("p-owner"));
                    assert!(nodes[domain].support.materialize_for_test().len() < before);
                }
            }
            assert!(
                matches!(replay(&result, &nodes), Err(ValidationFailure::Internal(_))),
                "mutation {mutation}"
            );
        }
        result.prepared.object = example("A").prepared.object;
        assert!(matches!(
            replay(&result, &result.nodes),
            Err(ValidationFailure::Internal(_))
        ));
    }
}
