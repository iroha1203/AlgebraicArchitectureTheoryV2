//! 単純な有限 Law 族行（非依存・非数値）での `ordinary` / `field_read` 適格判定。
use super::*;

impl Environment<'_> {
    pub(super) fn ordinary_family_instance(
        &self,
        graph: &Graph,
        context: crate::observed::call::Context,
    ) -> Result<bool, ValidationFailure> {
        if !self.ordinary_answer_context()
            || self.state.universal_context.borrow().is_some()
            || context.frame.is_some()
            || context.case.is_some()
        {
            return Ok(false);
        }
        let Some(index) = context.instance else {
            return Ok(false);
        };
        let Some(record) = graph.instances.get(index) else {
            return Ok(false);
        };
        if record.caller.instance.is_some()
            || record.caller.frame.is_some()
            || record.caller.iteration.is_some()
            || context.request != record.caller.request
        {
            return Ok(false);
        }
        if !self.family_source_root(graph, record.source)? {
            return Ok(false);
        }
        let (_, plan) = self.family_request(graph, record.source)?;
        Ok(!plan.dependent && plan.numeric.is_empty())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::observed::{data, evaluate_observed_bytes};
    use archsig_common::control::Control;
    use archsig_input::input::InputSources;
    use std::{cell::Cell, rc::Rc};

    #[test]
    fn unbound_family_row_emits_ordinary_and_field_evaluations_and_passes_recheck() {
        let law = include_str!("../../../../../../tests/fixtures/counter.law").replace(
            "view amount(s: State): Z = s.count;",
            r#"law required tagged(s: State): let ok = "ok" = "ok" in ok and (s.count = 2);
               law required guarded(s: State) when s.count > 0: ("ok" = "ok") and (s.count >= 2);"#,
        );
        let sources = InputSources::from_bytes(
            vec![include_bytes!("../../../../../../tests/fixtures/counter.atoms.json").to_vec()],
            law.into_bytes(),
            include_bytes!("../../../../../../tests/fixtures/counter.archmap.json").to_vec(),
        );
        let ordinary_hits = Rc::new(Cell::new(0usize));
        let field_hits = Rc::new(Cell::new(0usize));
        let o_hits = ordinary_hits.clone();
        let f_hits = field_hits.clone();
        data::observe_iterations(move |_, context, phase, _| {
            if context.instance.is_some() {
                if phase == "ordinary_evaluation" {
                    o_hits.set(o_hits.get() + 1);
                } else if phase == "field_read" {
                    f_hits.set(f_hits.get() + 1);
                }
            }
        });
        let result = evaluate_observed_bytes(
            sources,
            &["t=check(CountCheck.tagged)", "g=check(CountCheck.guarded)"],
            &Control::unlimited(),
        );
        data::clear_iteration_observer();
        let result = result.unwrap();
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        assert!(
            ordinary_hits.get() > 0,
            "family row should hit ordinary_evaluation"
        );
        assert!(field_hits.get() > 0, "family row should hit field_read");
        let verified_hits = Rc::new(Cell::new(0usize));
        let v_hits = verified_hits.clone();
        data::observe_iterations(move |_, context, phase, _| {
            if context.instance.is_some() && phase == "field_read_verified" {
                v_hits.set(v_hits.get() + 1);
            }
        });
        let control = Control::unlimited();
        let env = Environment::with_requests(
            result.prepared.inputs(),
            result.prepared.requests().requests(),
            &control,
        )
        .unwrap();
        let mut graph = Graph::new(&control);
        graph.requests = result.prepared.requests().requests().to_vec().into();
        graph.checked_answers = result.answers.iter().cloned().enumerate().collect();
        graph.frames = result.frames.clone();
        graph.iterations = result.iterations.clone();
        graph.instances = result.instances.clone();
        graph.cases = result.cases.clone();
        graph.universal_witnesses = result.universal_witnesses.clone();
        for (index, node) in result.nodes.iter().enumerate() {
            graph.active = result.contexts[index];
            env.validate(&graph, node).unwrap();
            graph.push(node.clone()).unwrap();
        }
        data::clear_iteration_observer();
        assert!(
            verified_hits.get() > 0,
            "cold recheck should hit field_read_verified"
        );
    }
}
