//! 汎用 3 色 DFS トポロジカルソート・閉路検出ヘルパ。

use crate::error::LangResult;
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mark {
    Visiting,
    Done,
}

/// 決定的な探索順（`nodes` イテレータ順）で 3 色 DFS を行い、
/// 閉路なしなら帰りがけ（post-order）のトポロジカル順序を返す。
pub(crate) fn topo_sort_dag<'a, I, N, E>(
    nodes: I,
    mut neighbors: N,
    mut on_cycle: E,
) -> LangResult<Vec<String>>
where
    I: IntoIterator<Item = &'a str>,
    N: FnMut(&str) -> LangResult<Vec<&'a str>>,
    E: FnMut(&str) -> crate::error::LangError,
{
    fn dfs<'a, N, E>(
        node: &str,
        marks: &mut HashMap<String, Mark>,
        order: &mut Vec<String>,
        neighbors: &mut N,
        on_cycle: &mut E,
    ) -> LangResult<()>
    where
        N: FnMut(&str) -> LangResult<Vec<&'a str>>,
        E: FnMut(&str) -> crate::error::LangError,
    {
        match marks.get(node) {
            Some(Mark::Done) => return Ok(()),
            Some(Mark::Visiting) => return Err(on_cycle(node)),
            None => {}
        }
        marks.insert(node.to_owned(), Mark::Visiting);
        let nexts = neighbors(node)?;
        for next in nexts {
            dfs(next, marks, order, neighbors, on_cycle)?;
        }
        marks.insert(node.to_owned(), Mark::Done);
        order.push(node.to_owned());
        Ok(())
    }

    let mut marks = HashMap::new();
    let mut order = Vec::new();
    for node in nodes {
        dfs(node, &mut marks, &mut order, &mut neighbors, &mut on_cycle)?;
    }
    Ok(order)
}
