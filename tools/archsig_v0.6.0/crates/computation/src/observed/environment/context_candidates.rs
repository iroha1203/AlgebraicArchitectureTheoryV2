//! 同じ検査epochの不変Graphから、Contextごとの候補位置だけを索引化する。
use super::*;
use std::{ops::Range, rc::Rc};

#[derive(Default)]
pub(super) struct ContextIndex {
    covered_len: usize,
    positions: BTreeMap<super::super::call::Context, Rc<Vec<usize>>>,
    by_instance_root: BTreeMap<usize, Rc<Vec<usize>>>,
    scratch: Option<ScratchContexts>,
}

struct ScratchContexts {
    cutoff: usize,
    changed: BTreeSet<super::super::call::Context>,
    changed_instance_roots: BTreeSet<usize>,
}

impl ContextIndex {
    pub(super) fn checkpoint(&mut self, cutoff: usize) {
        self.scratch = Some(ScratchContexts {
            cutoff,
            changed: BTreeSet::new(),
            changed_instance_roots: BTreeSet::new(),
        });
    }

    fn append(&mut self, context: super::super::call::Context, position: usize) {
        debug_assert_eq!(position, self.covered_len);
        if let Some(scratch) = &mut self.scratch
            && position >= scratch.cutoff
        {
            scratch.changed.insert(context);
            if let Some(instance) = context.instance
                && context.frame.is_none()
                && context.iteration.is_none()
            {
                scratch.changed_instance_roots.insert(instance);
            }
        }
        Rc::make_mut(self.positions.entry(context).or_default()).push(position);
        if let Some(instance) = context.instance
            && context.frame.is_none()
            && context.iteration.is_none()
        {
            Rc::make_mut(self.by_instance_root.entry(instance).or_default()).push(position);
        }
        // Keep the indexed prefix consistent before the next stop checkpoint.
        self.covered_len = position + 1;
    }

    pub(super) fn rollback(&mut self) {
        let scratch = self.scratch.as_mut().expect("context index checkpoint");
        self.covered_len = self.covered_len.min(scratch.cutoff);
        for context in std::mem::take(&mut scratch.changed) {
            let mut entry = match self.positions.entry(context) {
                std::collections::btree_map::Entry::Occupied(entry) => entry,
                _ => unreachable!("indexed scratch context"),
            };
            let length = entry
                .get()
                .partition_point(|&position| position < scratch.cutoff);
            if length == 0 {
                entry.remove();
            } else {
                Rc::make_mut(entry.get_mut()).truncate(length);
            }
        }
        for instance in std::mem::take(&mut scratch.changed_instance_roots) {
            let mut entry = match self.by_instance_root.entry(instance) {
                std::collections::btree_map::Entry::Occupied(entry) => entry,
                _ => unreachable!("indexed scratch instance root"),
            };
            let length = entry
                .get()
                .partition_point(|&position| position < scratch.cutoff);
            if length == 0 {
                entry.remove();
            } else {
                Rc::make_mut(entry.get_mut()).truncate(length);
            }
        }
    }
}

pub(super) enum CandidateIndices {
    All(Range<usize>),
    Context {
        positions: Rc<Vec<usize>>,
        next: usize,
        end: usize,
    },
}
impl Iterator for CandidateIndices {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        match self {
            Self::All(range) => range.next(),
            Self::Context {
                positions,
                next,
                end,
            } => {
                if *next == *end {
                    None
                } else {
                    let index = positions[*next];
                    *next += 1;
                    Some(index)
                }
            }
        }
    }
}

impl Environment<'_> {
    pub(super) fn context_candidates(
        &self,
        graph: &Graph,
        limit: usize,
    ) -> Result<CandidateIndices, ValidationFailure> {
        self.context_candidates_for(graph, self.current_context(graph), limit)
    }

    fn ensure_context_index_synced(&self, graph: &Graph) -> Result<bool, ValidationFailure> {
        // nested sessionだけでは同一Graphとは限らない。context_atのactive fallbackも保つ。
        if self.state.validation_graph.get() != Some(graph as *const Graph)
            || graph.contexts.len() != graph.nodes.len()
        {
            return Ok(false);
        }
        self.tick()?;
        // rootのsnapshot照合が成功したprefixだけを引き継ぎ、clear_validationで同時破棄する。
        let covered = self.results.cache.borrow().context_candidates.covered_len;
        if covered > graph.nodes.len() {
            return Ok(false);
        }
        for position in covered..graph.nodes.len() {
            self.tick()?;
            let entry_context = graph.context_at(position);
            let mut cache = self.results.cache.borrow_mut();
            cache.context_candidates.append(entry_context, position);
        }
        self.tick()?;
        Ok(true)
    }

    pub(super) fn context_candidates_for(
        &self,
        graph: &Graph,
        context: super::super::call::Context,
        limit: usize,
    ) -> Result<CandidateIndices, ValidationFailure> {
        self.context_candidates_range_for(graph, context, 0, limit)
    }

    pub(super) fn context_candidates_range(
        &self,
        graph: &Graph,
        start: usize,
        limit: usize,
    ) -> Result<CandidateIndices, ValidationFailure> {
        self.context_candidates_range_for(graph, self.current_context(graph), start, limit)
    }

    pub(super) fn context_candidates_range_for(
        &self,
        graph: &Graph,
        context: super::super::call::Context,
        start: usize,
        limit: usize,
    ) -> Result<CandidateIndices, ValidationFailure> {
        let limit = limit.min(graph.nodes.len());
        let start = start.min(limit);
        if !self.ensure_context_index_synced(graph)? {
            return Ok(CandidateIndices::All(start..limit));
        }
        let cache = self.results.cache.borrow();
        let index = &cache.context_candidates;
        let Some(positions) = index.positions.get(&context).cloned() else {
            return Ok(CandidateIndices::All(0..0));
        };
        let next = if start == 0 {
            0
        } else {
            positions.partition_point(|&position| position < start)
        };
        let end = positions.partition_point(|&position| position < limit);
        // 所有Rcを返してRefCell借用を解放し、候補の再検査からの再入を許す。
        Ok(CandidateIndices::Context {
            positions,
            next,
            end,
        })
    }

    pub(super) fn instance_root_candidates(
        &self,
        graph: &Graph,
        instance: usize,
        limit: usize,
    ) -> Result<CandidateIndices, ValidationFailure> {
        let limit = limit.min(graph.nodes.len());
        if !self.ensure_context_index_synced(graph)? {
            return Ok(CandidateIndices::All(0..limit));
        }
        let cache = self.results.cache.borrow();
        let index = &cache.context_candidates;
        let Some(positions) = index.by_instance_root.get(&instance).cloned() else {
            return Ok(CandidateIndices::All(0..0));
        };
        let end = positions.partition_point(|&position| position < limit);
        Ok(CandidateIndices::Context {
            positions,
            next: 0,
            end,
        })
    }
}

#[cfg(test)]
mod tests;
