//! 同じ原始代入ごとに、全対象の元Law parameter域を読む。
use super::*;
mod sink;
use sink::{DetailedParameters, ParameterCarriers, ParameterSink};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::observed) enum ParameterRealizationState {
    Pending,
    Ready,
    Incomplete,
    OutsideFinite { position: Fact, ty: Type },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::observed) struct ParameterRealization {
    pub point: usize,
    /// 元readingsのobjects順。各行は元instanceと実parameter直積を保持する。
    pub objects: Vec<ObjectLawInstances>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::observed) struct FiniteParameterRealizations<S = DetailedParameters> {
    sources: InputSources,
    readings: ObjectReadingInstances,
    law_dependencies: bool,
    pub positions: Vec<Fact>,
    pub types: Vec<Type>,
    pub domain: Vec<Vec<Scalar>>,
    pub domain_complete: bool,
    pub observed_point: Option<usize>,
    storage: S,
    pub state: ParameterRealizationState,
}
pub(in crate::observed) struct ParameterRealizationFailure<S = DetailedParameters> {
    pub cause: ValidationFailure,
    pub partial: Option<Box<FiniteParameterRealizations<S>>>,
}
impl<S> std::fmt::Debug for ParameterRealizationFailure<S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ParameterRealizationFailure")
            .field("cause", &self.cause)
            .field("has_partial", &self.partial.is_some())
            .finish()
    }
}
impl<S: ParameterSink> FiniteParameterRealizations<S> {
    pub(in crate::observed) fn is_complete(&self) -> bool {
        self.domain_complete && self.state == ParameterRealizationState::Ready
    }
    pub(in crate::observed) fn readings(&self) -> &ObjectReadingInstances {
        &self.readings
    }
    #[cfg(test)]
    pub(in crate::observed) fn recheck(
        &self,
        inputs: &CheckedInputs,
        readings: &ObjectReadingInstances,
        c: &Control,
    ) -> Result<(), ParameterRealizationFailure<S>> {
        if inputs.sources() != &self.sources || readings != &self.readings {
            return Err(ParameterRealizationFailure {
                cause: internal!("parameter代入族の元三入力またはreadingsが違う").into(),
                partial: None,
            });
        }
        let expected = compute_sink::<S>(inputs, readings, self.law_dependencies, c)?;
        if self != &expected {
            return Err(ParameterRealizationFailure {
                cause: internal!("parameter代入族が元対象・instance・型域・直積と違う").into(),
                partial: None,
            });
        }
        Ok(())
    }
}
impl std::ops::Deref for FiniteParameterRealizations {
    type Target = DetailedParameters;
    fn deref(&self) -> &Self::Target {
        &self.storage
    }
}
impl std::ops::DerefMut for FiniteParameterRealizations {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.storage
    }
}
fn evaluated_objects(
    inputs: &CheckedInputs,
    sources: &Arc<InputSources>,
    selections: &[Arc<Selection>],
    values: &[(Fact, Scalar)],
    e: &Environment<'_>,
    c: &Control,
) -> Result<Vec<ObjectLawInstances>, ValidationFailure> {
    // 同じ候補の全対象は同じ全位置・全値を保持する。候補をまたいで共有しない。
    let valuation = Arc::new(values.to_vec());
    let mut objects = vec![];
    for selection in selections {
        tick(c)?;
        let mut object = ObjectLawInstances {
            sources: sources.clone(),
            selection: selection.clone(),
            valuation: Some(valuation.clone()),
            entries: Vec::with_capacity(
                selection
                    .instances
                    .iter()
                    .filter(|instance| instance.declaration().kind == "law")
                    .count(),
            ),
            complete: false,
        };
        populate_with_environment(inputs, &mut object, c, e)?;
        objects.push(object);
    }
    Ok(objects)
}
fn populate_realizations<S: ParameterSink>(
    inputs: &CheckedInputs,
    result: &mut FiniteParameterRealizations<S>,
    selections: &[Arc<Selection>],
    c: &Control,
) -> Result<(), ValidationFailure> {
    let template = Environment::new(inputs, c)?;
    let sources = Arc::new(inputs.sources().clone());
    let mut positions: BTreeSet<Fact> = BTreeSet::new();
    let (stable_storage, complete) = loop {
        tick(c)?;
        loop {
            let mut expanded = positions.clone();
            for p in &positions {
                let field = template.indexes.field(
                    &template.state,
                    &p.snapshot,
                    &p.subject,
                    p.field
                        .as_deref()
                        .ok_or(internal!("parameter依存位置のfieldがない"))?,
                )?;
                type_dependencies(&template, p, &field.ty, &mut expanded)?;
            }
            if expanded == positions {
                break;
            }
            positions = expanded;
        }
        result.positions = positions.iter().cloned().collect();
        let Some((types, candidates)) = domains(&template, &result.positions)? else {
            for p in &result.positions {
                if domains(&template, std::slice::from_ref(p))?.is_none() {
                    let field = template.indexes.field(
                        &template.state,
                        &p.snapshot,
                        &p.subject,
                        p.field
                            .as_deref()
                            .ok_or(internal!("parameter依存fieldがない"))?,
                    )?;
                    result.state = ParameterRealizationState::OutsideFinite {
                        position: p.clone(),
                        ty: field.ty.clone(),
                    };
                    return Ok(());
                }
            }
            return Err(internal!("parameter代入族の非有限位置が特定できない").into());
        };
        let mut discovered = positions.clone();
        let mut admissible = vec![];
        let mut storage = S::default();
        let mut complete = true;
        let mut failure = None;
        for candidate in candidates {
            c.checkpoint(Checkpoint::FiniteIteration)?;
            let values: Vec<_> = result
                .positions
                .iter()
                .cloned()
                .zip(candidate.iter().cloned())
                .collect();
            let mut e = template.primitive_dependency_probe_from(&values, c)?;
            *e.state.primitive_reads.borrow_mut() = Some(BTreeSet::new());
            let mut evaluated = evaluated_objects(inputs, &sources, selections, &values, &e, c);
            if result.law_dependencies {
                if let Ok(objects) = &evaluated {
                    if let Err(cause) =
                        automatic::discover_law_reads(inputs, selections, objects, &mut e, c)
                    {
                        evaluated = Err(cause);
                    }
                }
            }
            if let Some(reads) = e.state.primitive_reads.borrow().as_ref() {
                discovered.extend(reads.iter().cloned());
            }
            if let Err(ValidationFailure::Stop(stop)) = evaluated {
                return Err(stop.into());
            }
            // 依存発見passの未固定値で、候補やparameter行を枝刈りしない。
            if e.primitive_constraints_hold(c)? {
                match evaluated {
                    Ok(objects) => {
                        complete &= objects.iter().all(ObjectLawInstances::is_complete);
                        storage.accept(objects, &result.readings, c)?;
                        admissible.push(candidate);
                    }
                    Err(cause) if failure.is_none() => failure = Some(cause),
                    Err(_) => {}
                }
            }
        }
        if discovered != positions {
            positions = discovered;
            continue;
        }
        if let Some(cause) = failure {
            return Err(cause);
        }
        result.types = types;
        result.domain = admissible;
        result.domain_complete = true;
        // 依存が閉じ、原始制約を通ったpassの値だけを採用する。
        // 拡大passや途中停止のrowsは局所変数のまま破棄する。
        break (storage, complete);
    };
    let mut observed = vec![];
    let mut all_known = true;
    for p in &result.positions {
        tick(c)?;
        let field = template.indexes.field(
            &template.state,
            &p.snapshot,
            &p.subject,
            p.field
                .as_deref()
                .ok_or(internal!("元parameter依存fieldがない"))?,
        )?;
        match &field.slot {
            Slot::Known { value, .. } => observed.push(
                scalar_from(value, &field.ty, inputs.law(), c)?
                    .ok_or(internal!("元parameter依存値が読めない"))?,
            ),
            Slot::Missing => all_known = false,
        }
    }
    if all_known {
        for (point, values) in result.domain.iter().enumerate() {
            tick(c)?;
            let mut equal = values.len() == observed.len();
            for (a, b) in values.iter().zip(&observed) {
                equal &= data::equal(a, b, c)?;
            }
            if equal && result.observed_point.replace(point).is_some() {
                return Err(internal!("parameter代入族の元観測点が重複").into());
            }
        }
    }
    result.storage = stable_storage;
    result.storage.finish(c)?;
    tick(c)?;
    result.state = if complete {
        ParameterRealizationState::Ready
    } else {
        ParameterRealizationState::Incomplete
    };
    Ok(())
}
#[cfg(test)]
pub(in crate::observed) fn finite_parameter_realizations(
    inputs: &CheckedInputs,
    readings: &ObjectReadingInstances,
    c: &Control,
) -> Result<FiniteParameterRealizations, ParameterRealizationFailure> {
    compute(inputs, readings, false, c)
}
#[cfg(test)]
fn compute(
    inputs: &CheckedInputs,
    readings: &ObjectReadingInstances,
    law_dependencies: bool,
    c: &Control,
) -> Result<FiniteParameterRealizations, ParameterRealizationFailure> {
    compute_sink::<DetailedParameters>(inputs, readings, law_dependencies, c)
}
fn compute_sink<S: ParameterSink>(
    inputs: &CheckedInputs,
    readings: &ObjectReadingInstances,
    law_dependencies: bool,
    c: &Control,
) -> Result<FiniteParameterRealizations<S>, ParameterRealizationFailure<S>> {
    let fail = |cause| ParameterRealizationFailure {
        cause,
        partial: None,
    };
    readings
        .recheck(inputs, c)
        .map_err(|cause| fail(super::super::failure(cause)))?;
    let mut selections = vec![];
    for object in 0..readings.objects().len() {
        selections.push(Arc::new(
            Selection::compute(inputs, readings, object, c).map_err(fail)?,
        ));
    }
    let mut result = FiniteParameterRealizations {
        sources: inputs.sources().clone(),
        readings: readings.clone(),
        law_dependencies,
        positions: vec![],
        types: vec![],
        domain: vec![],
        domain_complete: false,
        observed_point: None,
        storage: S::default(),
        state: ParameterRealizationState::Pending,
    };
    if let Err(cause) = populate_realizations(inputs, &mut result, &selections, c) {
        return Err(ParameterRealizationFailure {
            cause,
            partial: Some(Box::new(result)),
        });
    }
    Ok(result)
}
#[cfg(test)]
mod tests;

pub(in crate::observed) mod automatic;
