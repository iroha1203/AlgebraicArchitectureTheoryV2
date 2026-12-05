//! `ModuleMap` ノードのコンパクト表現。巨大な疎行列（SNF の `left` 等）を
//! 密な `Json` オブジェクト配列として常駐させず、必要時のみ同一 `Json` を遅延生成する。

use crate::observed::result::{NodeRef, ValidationFailure};
use archsig_common::canonical::Json;
use std::collections::HashMap;

/// `ModuleMap` の遅延 wire 表現。
/// `rows > 0 && cols > 0` のときは既定成分 `default_entry`（先頭列の最頻値）と
/// それ以外の `(col, row, NodeRef)` 昇順列のみ保持し、巨大な零埋め行列の常駐メモリを削減する。
#[derive(Clone, Debug)]
pub(in crate::observed) struct ModuleMapWire {
    pub(in crate::observed) source: NodeRef,
    pub(in crate::observed) target: NodeRef,
    rows: usize,
    cols: usize,
    default_entry: Option<NodeRef>,
    /// `(col, row)` 昇順・一意の非既定成分。
    entries: Vec<(usize, usize, NodeRef)>,
}

impl ModuleMapWire {
    pub(in crate::observed) fn rows(&self) -> usize {
        self.rows
    }

    pub(in crate::observed) fn cols(&self) -> usize {
        self.cols
    }

    pub(in crate::observed) fn get(&self, col: usize, row: usize) -> NodeRef {
        debug_assert!(col < self.cols && row < self.rows);
        if let Ok(pos) = self
            .entries
            .binary_search_by_key(&(col, row), |&(c, r, _)| (c, r))
        {
            return self.entries[pos].2;
        }
        self.default_entry
            .expect("ModuleMapWire non-empty matrix has default_entry")
    }

    pub(in crate::observed) fn to_wire(&self) -> Json {
        let mut columns = Vec::with_capacity(self.cols);
        let mut cursor = 0usize;
        let default_wire = self.default_entry.map(|r| r.wire());
        for col in 0..self.cols {
            let mut column = Vec::with_capacity(self.rows);
            for row in 0..self.rows {
                if let Some(&(c, r, node)) = self.entries.get(cursor)
                    && c == col
                    && r == row
                {
                    column.push(node.wire());
                    cursor += 1;
                } else {
                    column.push(
                        default_wire
                            .as_ref()
                            .expect("ModuleMapWire non-empty matrix has default_entry")
                            .clone(),
                    );
                }
            }
            columns.push(Json::Arr(column));
        }
        Json::obj([
            ("source", self.source.wire()),
            ("target", self.target.wire()),
            ("columns", Json::Arr(columns)),
        ])
    }
}

impl PartialEq for ModuleMapWire {
    fn eq(&self, other: &Self) -> bool {
        if self.source != other.source
            || self.target != other.target
            || self.rows != other.rows
            || self.cols != other.cols
        {
            return false;
        }
        if self.default_entry == other.default_entry {
            return self.entries == other.entries;
        }
        for col in 0..self.cols {
            for row in 0..self.rows {
                if self.get(col, row) != other.get(col, row) {
                    return false;
                }
            }
        }
        true
    }
}

impl Eq for ModuleMapWire {}

/// 列単位のストリーミングから密な一時配列を持たずに `ModuleMapWire` を構築する。
pub(in crate::observed) struct ModuleMapBuilder {
    source: NodeRef,
    target: NodeRef,
    rows: Option<usize>,
    cols: usize,
    default_entry: Option<NodeRef>,
    entries: Vec<(usize, usize, NodeRef)>,
}

impl ModuleMapBuilder {
    pub(in crate::observed) fn new(source: NodeRef, target: NodeRef, expected_cols: usize) -> Self {
        let _ = expected_cols;
        Self {
            source,
            target,
            rows: None,
            cols: 0,
            default_entry: None,
            entries: Vec::new(),
        }
    }

    pub(in crate::observed) fn push_column(
        &mut self,
        values: &[NodeRef],
    ) -> Result<(), ValidationFailure> {
        let col = self.cols;
        self.cols += 1;
        match self.rows {
            None => {
                self.rows = Some(values.len());
                if !values.is_empty() {
                    let default = most_frequent_ref(values);
                    self.default_entry = Some(default);
                    for (row, &node) in values.iter().enumerate() {
                        if node != default {
                            self.entries.push((col, row, node));
                        }
                    }
                }
            }
            Some(expected_rows) => {
                if values.len() != expected_rows {
                    return Err(internal!("ModuleMap列次元が一致しない").into());
                }
                if let Some(default) = self.default_entry {
                    for (row, &node) in values.iter().enumerate() {
                        if node != default {
                            self.entries.push((col, row, node));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(in crate::observed) fn finish(self) -> ModuleMapWire {
        ModuleMapWire {
            source: self.source,
            target: self.target,
            rows: self.rows.unwrap_or(0),
            cols: self.cols,
            default_entry: self.default_entry,
            entries: self.entries,
        }
    }
}

fn most_frequent_ref(values: &[NodeRef]) -> NodeRef {
    let mut counts: HashMap<usize, usize> = HashMap::new();
    let mut best_id = values[0].0;
    let mut best_count = 0usize;
    for r in values {
        let c = counts.entry(r.0).or_insert(0);
        *c += 1;
        if *c > best_count || (*c == best_count && r.0 < best_id) {
            best_count = *c;
            best_id = r.0;
        }
    }
    NodeRef(best_id)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sparse_module_map_wire_matches_dense_json_and_equality() {
        let src = NodeRef(1);
        let dst = NodeRef(2);
        let z0 = NodeRef(10);
        let z1 = NodeRef(11);
        let mut b = ModuleMapBuilder::new(src, dst, 3);
        b.push_column(&[z1, z0, z0]).unwrap();
        b.push_column(&[z0, z1, z0]).unwrap();
        b.push_column(&[z0, z0, z1]).unwrap();
        let mm = b.finish();
        assert_eq!(mm.rows(), 3);
        assert_eq!(mm.cols(), 3);
        assert_eq!(mm.default_entry, Some(z0));
        assert_eq!(mm.entries.len(), 3);
        assert_eq!(mm.get(0, 0), z1);
        assert_eq!(mm.get(0, 1), z0);
        assert_eq!(mm.get(2, 2), z1);

        let expected = Json::obj([
            ("source", src.wire()),
            ("target", dst.wire()),
            (
                "columns",
                Json::Arr(vec![
                    Json::Arr(vec![z1.wire(), z0.wire(), z0.wire()]),
                    Json::Arr(vec![z0.wire(), z1.wire(), z0.wire()]),
                    Json::Arr(vec![z0.wire(), z0.wire(), z1.wire()]),
                ]),
            ),
        ]);
        assert_eq!(mm.to_wire(), expected);

        // 異なる default_entry で同じ論理行列を表しても PartialEq が成立すること。
        let alt = ModuleMapWire {
            source: src,
            target: dst,
            rows: 3,
            cols: 3,
            default_entry: Some(z1),
            entries: vec![
                (0, 1, z0),
                (0, 2, z0),
                (1, 0, z0),
                (1, 2, z0),
                (2, 0, z0),
                (2, 1, z0),
            ],
        };
        assert_eq!(mm, alt);
        assert_eq!(alt.to_wire(), expected);
    }

    #[test]
    fn empty_and_zero_row_module_map_wire() {
        let src = NodeRef(1);
        let dst = NodeRef(2);
        let empty = ModuleMapBuilder::new(src, dst, 0).finish();
        assert_eq!(
            empty.to_wire(),
            Json::obj([
                ("source", src.wire()),
                ("target", dst.wire()),
                ("columns", Json::Arr(vec![])),
            ])
        );

        let mut zero_rows = ModuleMapBuilder::new(src, dst, 2);
        zero_rows.push_column(&[]).unwrap();
        zero_rows.push_column(&[]).unwrap();
        let zr = zero_rows.finish();
        assert_eq!(
            zr.to_wire(),
            Json::obj([
                ("source", src.wire()),
                ("target", dst.wire()),
                (
                    "columns",
                    Json::Arr(vec![Json::Arr(vec![]), Json::Arr(vec![])])
                ),
            ])
        );
    }
}
