//! 支持は直factと共有因子の和。Fact列への射影は消費側が明示する。
use super::{Fact, FlatFacts, ValidationFailure};
use archsig_common::control::{Checkpoint, Control};
use std::{
    collections::{BTreeSet, HashMap, HashSet},
    hash::{BuildHasherDefault, Hasher},
    sync::{Arc, OnceLock},
};

#[derive(Clone)]
pub(crate) struct Support(Arc<Expression>);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UnionOrder {
    Fact,
    CanonicalWire,
}
#[derive(Debug)]
struct Expression {
    own: FlatFacts,
    factors: Vec<Support>,
    union: Option<UnionOrder>,
    materialized: OnceLock<FlatFacts>,
    own_strictly_sorted: OnceLock<bool>,
    own_sorted_set: OnceLock<FlatFacts>,
}
impl Default for Support {
    fn default() -> Self {
        Self::from(Vec::new())
    }
}
impl From<Vec<Fact>> for Support {
    fn from(own: Vec<Fact>) -> Self {
        Self::from(FlatFacts::from(own))
    }
}
impl From<FlatFacts> for Support {
    fn from(own: FlatFacts) -> Self {
        Self(Arc::new(Expression {
            own,
            factors: Vec::new(),
            union: None,
            materialized: OnceLock::new(),
            own_strictly_sorted: OnceLock::new(),
            own_sorted_set: OnceLock::new(),
        }))
    }
}
impl Support {
    /// 入力Scalar/Node/SourceAnalysis全体は保持しない。
    pub(crate) fn sum(mut own: Vec<Fact>, factors: impl IntoIterator<Item = Support>) -> Self {
        own.sort();
        own.dedup();
        let factors: Vec<_> = factors.into_iter().collect();
        if own.is_empty() && factors.len() == 1 {
            let factor = &factors[0];
            // 同じ比較順のunion、または空/単Fact葉だけは再正規化が恒等。
            // 未整列・重複のある一般leafやconcatは共有短絡しない。
            if factor.0.union == Some(UnionOrder::Fact)
                || (factor.0.factors.is_empty() && factor.0.own.len() <= 1)
            {
                return factor.clone();
            }
        }
        Self(Arc::new(Expression {
            own: own.into(),
            factors,
            union: Some(UnionOrder::Fact),
            materialized: OnceLock::new(),
            own_strictly_sorted: OnceLock::new(),
            own_sorted_set: OnceLock::new(),
        }))
    }
    /// 旧native factoryのwire canonical順を保つunion。
    pub(crate) fn sum_canonical(
        mut own: Vec<Fact>,
        factors: impl IntoIterator<Item = Support>,
    ) -> Self {
        own.sort_by_key(|fact| fact.wire().canonical());
        own.dedup();
        Self(Arc::new(Expression {
            own: own.into(),
            factors: factors.into_iter().collect(),
            union: Some(UnionOrder::CanonicalWire),
            materialized: OnceLock::new(),
            own_strictly_sorted: OnceLock::new(),
            own_sorted_set: OnceLock::new(),
        }))
    }
    /// 元factoryが整列・重複除去しなかった列の追記。
    pub(crate) fn concat(factors: impl IntoIterator<Item = Support>) -> Self {
        Self(Arc::new(Expression {
            own: FlatFacts::default(),
            factors: factors.into_iter().collect(),
            union: None,
            materialized: OnceLock::new(),
            own_strictly_sorted: OnceLock::new(),
            own_sorted_set: OnceLock::new(),
        }))
    }
    /// 表現の高速一致。意味上のFact集合同値とは区別する。
    pub(crate) fn same_recipe(&self, other: &Self) -> bool {
        self.compare_recipe(other, None)
            .expect("停止Control無しの表現比較")
    }
    /// 中断 checkpoint 付きで表現の高速一致を判定する。
    pub(crate) fn same_recipe_checked(
        &self,
        other: &Self,
        control: &Control,
    ) -> Result<bool, ValidationFailure> {
        self.compare_recipe(other, Some(control))
    }
    fn compare_recipe(
        &self,
        other: &Self,
        control: Option<&Control>,
    ) -> Result<bool, ValidationFailure> {
        if Arc::ptr_eq(&self.0, &other.0) {
            return Ok(true);
        }
        let mut pending = vec![(self, other)];
        let mut visited = BTreeSet::new();
        while let Some((left, right)) = pending.pop() {
            if let Some(control) = control {
                control
                    .checkpoint(Checkpoint::FiniteIteration)
                    .map_err(ValidationFailure::Stop)?;
            }
            if Arc::ptr_eq(&left.0, &right.0) {
                continue;
            }
            if !visited.insert((
                Arc::as_ptr(&left.0) as usize,
                Arc::as_ptr(&right.0) as usize,
            )) {
                continue;
            }
            if left.0.union != right.0.union
                || left.0.own != right.0.own
                || left.0.factors.len() != right.0.factors.len()
            {
                return Ok(false);
            }
            pending.extend(left.0.factors.iter().zip(&right.0.factors));
        }
        Ok(true)
    }
    pub(crate) fn matches_flat(
        &self,
        facts: &[Fact],
        control: &Control,
    ) -> Result<bool, ValidationFailure> {
        if self.0.factors.is_empty() {
            return Ok(self.0.own.as_slice() == facts);
        }
        Ok(self.to_flat_facts(control)?.as_slice() == facts)
    }
    pub(crate) fn is_empty(&self, control: &Control) -> Result<bool, ValidationFailure> {
        Ok(!self.any_fact(control, |_| true)?)
    }
    pub(crate) fn ptr_id(&self) -> usize {
        Arc::as_ptr(&self.0) as usize
    }
    pub(crate) fn factors(&self) -> &[Support] {
        &self.0.factors
    }
    pub(crate) fn direct_facts(&self) -> &[Fact] {
        &self.0.own
    }
    /// 与えられた実producerから得た支持を検査してから比較する。
    /// 共有handleは最適化だけであり、別factorization/旧flatも拒否しない。
    pub(crate) fn same_facts(
        &self,
        other: &Self,
        control: &Control,
    ) -> Result<bool, ValidationFailure> {
        if self.compare_recipe(other, Some(control))? {
            return Ok(true);
        }
        if let Some(equal) = self.same_union_facts(other, control)? {
            return Ok(equal);
        }
        Ok(self.to_flat_facts(control)? == other.to_flat_facts(control)?)
    }
    fn own_is_strictly_sorted(&self) -> bool {
        if self.0.union == Some(UnionOrder::Fact) || self.0.own.len() <= 1 {
            return true;
        }
        *self
            .0
            .own_strictly_sorted
            .get_or_init(|| self.0.own.windows(2).all(|w| w[0] < w[1]))
    }
    fn sorted_own_facts<'a>(&'a self, control: &Control) -> Result<&'a [Fact], ValidationFailure> {
        if self.own_is_strictly_sorted() {
            return Ok(self.0.own.as_slice());
        }
        if let Some(cached) = self.0.own_sorted_set.get() {
            return Ok(cached.as_slice());
        }
        let mut sorted = Vec::with_capacity(self.0.own.len());
        for fact in self.0.own.iter() {
            control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(ValidationFailure::Stop)?;
            sorted.push(fact.clone());
        }
        sorted.sort();
        sorted.dedup();
        let flat = FlatFacts::from(sorted);
        let _ = self.0.own_sorted_set.set(flat);
        Ok(self
            .0
            .own_sorted_set
            .get()
            .expect("own_sorted_set initialized")
            .as_slice())
    }
    fn is_fact_union_normalized(&self) -> bool {
        self.0.union == Some(UnionOrder::Fact)
            || (self.0.factors.is_empty() && self.own_is_strictly_sorted())
    }
    /// 小規模な直接因子列（各16件以下）で `superset` が `subset` 自身を直接因子に含み、
    /// 残りの直接因子もすべて空または `subset` の直接因子に含まれる場合、
    /// ヒープ確保なしで同値を判定する。大規模な因子列は直後の O(|A|+|B|) かつ
    /// checkpoint 付きの `same_pruned_direct_roots` へ委ねる。
    fn direct_factor_subset_eq(subset: &Self, superset: &Self) -> bool {
        const DIRECT_SUBSET_FACTOR_LIMIT: usize = 16;
        if !superset.0.own.is_empty()
            || superset.0.factors.is_empty()
            || superset.0.factors.len() > DIRECT_SUBSET_FACTOR_LIMIT
            || subset.0.factors.len() > DIRECT_SUBSET_FACTOR_LIMIT
        {
            return false;
        }
        let sub_id = subset.ptr_id();
        let mut saw_sub = false;
        for factor in &superset.0.factors {
            let id = factor.ptr_id();
            if id == sub_id {
                saw_sub = true;
                continue;
            }
            if factor.0.own.is_empty() && factor.0.factors.is_empty() {
                continue;
            }
            if !subset.0.factors.iter().any(|f| f.ptr_id() == id) {
                return false;
            }
        }
        saw_sub
    }
    /// 両側が UnionOrder::Fact で正規化される場合、共通の因子・own バッファを相殺して
    /// 巨大な共有因子を展開せずに集合同値を判定する。
    fn same_union_facts(
        &self,
        other: &Self,
        control: &Control,
    ) -> Result<Option<bool>, ValidationFailure> {
        if !self.is_fact_union_normalized() || !other.is_fact_union_normalized() {
            return Ok(None);
        }
        if Self::direct_factor_subset_eq(self, other) || Self::direct_factor_subset_eq(other, self)
        {
            return Ok(Some(true));
        }
        if self.same_pruned_direct_roots(other, control)? {
            return Ok(Some(true));
        }
        let own_a = collect_reachable_own_slices(self, None, control)?;
        let own_b = collect_reachable_own_slices(other, None, control)?;
        let mut only_a: Vec<&[Fact]> = Vec::new();
        let mut shared: Vec<(&Support, &[Fact], bool)> = Vec::new();
        for (&key, &(owner, slice, sorted)) in &own_a {
            control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(ValidationFailure::Stop)?;
            if let Some(&(_, _, sorted_b)) = own_b.get(&key) {
                shared.push((owner, slice, sorted || sorted_b));
            } else {
                only_a.push(slice);
            }
        }
        let mut only_b: Vec<&[Fact]> = Vec::new();
        for (&key, &(_, slice, _)) in &own_b {
            control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(ValidationFailure::Stop)?;
            if !own_a.contains_key(&key) {
                only_b.push(slice);
            }
        }
        if only_a.is_empty() && only_b.is_empty() {
            return Ok(Some(true));
        }
        let mut facts_a: BTreeSet<&Fact> = BTreeSet::new();
        for slice in only_a {
            for fact in slice {
                control
                    .checkpoint(Checkpoint::FiniteIteration)
                    .map_err(ValidationFailure::Stop)?;
                facts_a.insert(fact);
            }
        }
        let mut facts_b: BTreeSet<&Fact> = BTreeSet::new();
        for slice in only_b {
            for fact in slice {
                control
                    .checkpoint(Checkpoint::FiniteIteration)
                    .map_err(ValidationFailure::Stop)?;
                facts_b.insert(fact);
            }
        }
        if facts_a == facts_b {
            return Ok(Some(true));
        }
        // 対称差のすべての Fact が shared に含まれるときに限り両集合は一致する。
        // 大きな未整列 slice は対象葉の整列済み集合を一度だけ構築して二分探索する（probe 時は従来通りフォールバック）。
        const LINEAR_SCAN_LIMIT: usize = 32;
        #[cfg(any(test, feature = "test-support"))]
        let skip_cache = control.has_probe();
        #[cfg(not(any(test, feature = "test-support")))]
        let skip_cache = false;
        if skip_cache
            && shared
                .iter()
                .any(|&(_, slice, sorted)| !sorted && slice.len() > LINEAR_SCAN_LIMIT)
        {
            return Ok(None);
        }
        let mut sorted_shared: Vec<&[Fact]> = Vec::with_capacity(shared.len());
        let mut small_unsorted: Vec<&[Fact]> = Vec::new();
        for (owner, slice, sorted) in shared {
            if sorted {
                sorted_shared.push(slice);
            } else if slice.len() <= LINEAR_SCAN_LIMIT {
                small_unsorted.push(slice);
            } else {
                sorted_shared.push(owner.sorted_own_facts(control)?);
            }
        }
        for fact in facts_a
            .difference(&facts_b)
            .chain(facts_b.difference(&facts_a))
        {
            control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(ValidationFailure::Stop)?;
            let found = sorted_shared
                .iter()
                .any(|slice| slice.binary_search(fact).is_ok())
                || small_unsorted.iter().any(|slice| slice.contains(fact));
            if !found {
                return Ok(Some(false));
            }
        }
        Ok(Some(true))
    }
    /// 直接因子に共通の root がある場合、その共有部分 DAG を展開せずに差分側だけで
    /// 一致を検証する（不一致時は false を返し完全走査へフォールバックする）。
    fn same_pruned_direct_roots(
        &self,
        other: &Self,
        control: &Control,
    ) -> Result<bool, ValidationFailure> {
        if self.0.factors.is_empty() && other.0.factors.is_empty() {
            return Ok(false);
        }
        let mut roots_a: PtrSet<usize> =
            HashSet::with_capacity_and_hasher(self.0.factors.len() + 1, Default::default());
        roots_a.insert(self.ptr_id());
        for factor in &self.0.factors {
            control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(ValidationFailure::Stop)?;
            roots_a.insert(factor.ptr_id());
        }
        let mut shared_roots: PtrSet<usize> = HashSet::default();
        if roots_a.contains(&other.ptr_id()) {
            shared_roots.insert(other.ptr_id());
        }
        for factor in &other.0.factors {
            control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(ValidationFailure::Stop)?;
            if roots_a.contains(&factor.ptr_id()) {
                shared_roots.insert(factor.ptr_id());
            }
        }
        if shared_roots.is_empty() {
            return Ok(false);
        }
        let own_a = collect_reachable_own_slices(self, Some(&shared_roots), control)?;
        let own_b = collect_reachable_own_slices(other, Some(&shared_roots), control)?;
        if own_a.len() != own_b.len() {
            return Ok(false);
        }
        Ok(own_a.keys().all(|k| own_b.contains_key(k)))
    }
    /// 順序非依存のquery専用。同じ共有因子は一度だけ訪問する。
    /// 元配列の順序・重複を配送するAPIとしては使用しない。
    pub(crate) fn visit_facts(
        &self,
        control: &Control,
        mut visit: impl FnMut(&Fact),
    ) -> Result<(), ValidationFailure> {
        self.try_visit_facts(control, |fact| {
            visit(fact);
            Ok(())
        })
    }
    pub(crate) fn try_visit_facts(
        &self,
        control: &Control,
        mut visit: impl FnMut(&Fact) -> Result<(), ValidationFailure>,
    ) -> Result<(), ValidationFailure> {
        let mut pending = vec![self];
        let mut visited = BTreeSet::new();
        while let Some(support) = pending.pop() {
            control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(ValidationFailure::Stop)?;
            if !visited.insert(Arc::as_ptr(&support.0) as usize) {
                continue;
            }
            for fact in &support.0.own {
                control
                    .checkpoint(Checkpoint::FiniteIteration)
                    .map_err(ValidationFailure::Stop)?;
                visit(fact)?;
            }
            pending.extend(support.0.factors.iter());
        }
        Ok(())
    }
    pub(crate) fn any_fact(
        &self,
        control: &Control,
        mut predicate: impl FnMut(&Fact) -> bool,
    ) -> Result<bool, ValidationFailure> {
        let mut pending = vec![self];
        let mut visited = BTreeSet::new();
        while let Some(support) = pending.pop() {
            control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(ValidationFailure::Stop)?;
            if !visited.insert(Arc::as_ptr(&support.0) as usize) {
                continue;
            }
            for fact in &support.0.own {
                control
                    .checkpoint(Checkpoint::FiniteIteration)
                    .map_err(ValidationFailure::Stop)?;
                if predicate(fact) {
                    return Ok(true);
                }
            }
            pending.extend(support.0.factors.iter());
        }
        Ok(false)
    }
    /// 列/unionそれぞれの順序で最初の一致だけを返す。Fact列は保持しない。
    pub(crate) fn find_fact(
        &self,
        control: &Control,
        mut predicate: impl FnMut(&Fact) -> bool,
    ) -> Result<Option<Fact>, ValidationFailure> {
        let mut pending = vec![self];
        while let Some(support) = pending.pop() {
            control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(ValidationFailure::Stop)?;
            if let Some(order) = support.0.union {
                let mut found: Option<Fact> = None;
                support.visit_facts(control, |fact| {
                    if predicate(fact)
                        && found.as_ref().is_none_or(|previous| match order {
                            UnionOrder::Fact => fact < previous,
                            UnionOrder::CanonicalWire => {
                                fact.wire().canonical() < previous.wire().canonical()
                            }
                        })
                    {
                        found = Some(fact.clone());
                    }
                })?;
                if found.is_some() {
                    return Ok(found);
                }
            } else {
                for fact in &support.0.own {
                    control
                        .checkpoint(Checkpoint::FiniteIteration)
                        .map_err(ValidationFailure::Stop)?;
                    if predicate(fact) {
                        return Ok(Some(fact.clone()));
                    }
                }
                pending.extend(support.0.factors.iter().rev());
            }
        }
        Ok(None)
    }
    fn cached_sorted_facts(&self) -> Option<&FlatFacts> {
        if self.0.factors.is_empty() && self.own_is_strictly_sorted() {
            return Some(&self.0.own);
        }
        if self.0.union == Some(UnionOrder::Fact) {
            return self.0.materialized.get();
        }
        None
    }
    fn try_merge_sorted_union(
        &self,
        control: &Control,
    ) -> Result<Option<FlatFacts>, ValidationFailure> {
        if self.0.union != Some(UnionOrder::Fact)
            || self.0.factors.is_empty()
            || self.0.factors.len() > 4
        {
            return Ok(None);
        }
        let mut factor_slices: Vec<&FlatFacts> = Vec::with_capacity(self.0.factors.len());
        for factor in &self.0.factors {
            let Some(cached) = factor.cached_sorted_facts() else {
                return Ok(None);
            };
            factor_slices.push(cached);
        }
        // 単一因子で own がすべて既含なら Arc 共有で O(|own| log N) 短絡する。
        if factor_slices.len() == 1 {
            let base = factor_slices[0];
            let mut all_present = true;
            for fact in &self.0.own {
                control
                    .checkpoint(Checkpoint::FiniteIteration)
                    .map_err(ValidationFailure::Stop)?;
                if base.binary_search(fact).is_err() {
                    all_present = false;
                    break;
                }
            }
            if all_present {
                return Ok(Some(base.clone()));
            }
        }
        // 整列済み因子同士を線形マージ（Fact::cmp の Arc::ptr_eq 短絡を活かし BTreeSet を回避）。
        let mut merged: Vec<Fact> = if self.0.own.is_empty() {
            Vec::new()
        } else {
            self.0.own.as_slice().to_vec()
        };
        for slice in factor_slices {
            if merged.is_empty() {
                merged = slice.as_slice().to_vec();
                continue;
            }
            if slice.is_empty() {
                continue;
            }
            merged = merge_sorted_fact_slices(&merged, slice.as_slice(), control)?;
        }
        Ok(Some(FlatFacts::from(merged)))
    }
    pub(crate) fn extend_into<C: Extend<Fact>>(
        &self,
        out: &mut C,
        control: &Control,
    ) -> Result<(), ValidationFailure> {
        out.extend(self.to_flat_facts(control)?.iter().cloned());
        Ok(())
    }
    pub(crate) fn to_flat_facts(&self, control: &Control) -> Result<FlatFacts, ValidationFailure> {
        control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(ValidationFailure::Stop)?;
        if self.0.factors.is_empty() {
            return Ok(self.0.own.clone());
        }
        #[cfg(any(test, feature = "test-support"))]
        let skip_cache = control.has_probe();
        #[cfg(not(any(test, feature = "test-support")))]
        let skip_cache = false;
        if !skip_cache && let Some(cached) = self.0.materialized.get() {
            return Ok(cached.clone());
        }
        let flat = if !skip_cache && let Some(merged) = self.try_merge_sorted_union(control)? {
            merged
        } else {
            FlatFacts::from(self.materialize(control)?)
        };
        if !skip_cache {
            let _ = self.0.materialized.set(flat.clone());
        }
        Ok(flat)
    }
    #[cfg(test)]
    pub(crate) fn shares_recipe_storage_for_test(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
    #[cfg(test)]
    pub(crate) fn shares_largest_fact_storage_for_test(&self, other: &Self) -> bool {
        fn largest(support: &Support) -> BTreeSet<(usize, usize)> {
            let mut pending = vec![support];
            let mut visited = BTreeSet::new();
            let mut buffers = BTreeSet::new();
            let mut max = 0;
            while let Some(support) = pending.pop() {
                if !visited.insert(Arc::as_ptr(&support.0) as usize) {
                    continue;
                }
                let len = support.0.own.len();
                if len > max {
                    buffers.clear();
                    max = len;
                }
                if len > 0 && len == max {
                    buffers.insert((len, support.0.own.as_ptr() as usize));
                }
                pending.extend(support.0.factors.iter());
            }
            buffers
        }
        let left = largest(self);
        let right = largest(other);
        !left.is_empty() && left.iter().any(|buffer| right.contains(buffer))
    }
    #[cfg(test)]
    pub(crate) fn materialize_for_test(&self) -> Vec<Fact> {
        self.materialize(&Control::unlimited())
            .expect("試験の明示Fact射影")
    }
    /// 既存cold改変試験は、独立したflat列へ射影した後でFactを改変する。
    #[cfg(test)]
    pub(crate) fn materialize_mut_for_test(&mut self) -> &mut Vec<Fact> {
        let facts = self.materialize_for_test();
        *self = Self::from(facts);
        Arc::get_mut(&mut self.0)
            .expect("新しい試験用葉")
            .own
            .make_owned()
    }
    pub(crate) fn materialize(&self, control: &Control) -> Result<Vec<Fact>, ValidationFailure> {
        #[cfg(test)]
        crate::observed::data::observe_actual(
            (0, 0),
            crate::observed::call::Context::default(),
            "support_materialize",
            0,
        );
        let mut output = Vec::new();
        let mut pending = vec![self];
        while let Some(support) = pending.pop() {
            control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(ValidationFailure::Stop)?;
            if let Some(order) = support.0.union {
                let mut facts = BTreeSet::new();
                support.visit_facts(control, |fact| {
                    facts.insert(fact.clone());
                })?;
                let mut facts: Vec<_> = facts.into_iter().collect();
                if order == UnionOrder::CanonicalWire {
                    facts.sort_by_key(|fact| fact.wire().canonical());
                }
                output.extend(facts);
            } else {
                for fact in &support.0.own {
                    control
                        .checkpoint(Checkpoint::FiniteIteration)
                        .map_err(ValidationFailure::Stop)?;
                    output.push(fact.clone());
                }
                pending.extend(support.0.factors.iter().rev());
            }
        }
        Ok(output)
    }
}
// Node/Partの表現比較にFact集合の展開を隠さない。rawの意味比較はsame_facts。
impl PartialEq for Support {
    fn eq(&self, other: &Self) -> bool {
        self.same_recipe(other)
    }
}
impl Eq for Support {}

// 最後のrootだけが深い因子鎖を保持していても、Arcの解放を再帰させない。
impl Drop for Expression {
    fn drop(&mut self) {
        let mut pending = std::mem::take(&mut self.factors);
        while let Some(Support(expression)) = pending.pop() {
            if let Ok(mut expression) = Arc::try_unwrap(expression) {
                pending.append(&mut expression.factors);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fact(subject: &str) -> Fact {
        Fact::from(archsig_input::archmap::FactData {
            snapshot: "snapshot".into(),
            subject: subject.into(),
            field: None,
            atom: None,
        })
    }
    #[test]
    fn leaf_preserves_order_and_duplicates_but_union_normalizes() {
        let control = Control::unlimited();
        let original = vec![fact("b"), fact("a"), fact("b")];
        let leaf = Support::from(original.clone());
        assert_eq!(leaf.materialize(&control).unwrap(), original);
        let union = Support::sum(vec![], [leaf]);
        assert_eq!(
            union.materialize(&control).unwrap(),
            vec![fact("a"), fact("b")]
        );
    }
    #[test]
    fn alternative_factorization_is_not_rejected_by_pointer_identity() {
        let control = Control::unlimited();
        let composed = Support::sum(vec![fact("b")], [Support::from(vec![fact("a")])]);
        let flat = Support::from(vec![fact("a"), fact("b")]);
        assert!(!composed.same_recipe(&flat));
        assert!(composed.same_facts(&flat, &control).unwrap());
    }
    #[test]
    fn normalized_single_factor_is_shared_without_changing_leaf_sequence_contract() {
        let ordered = Support::sum(vec![], [Support::from(vec![fact("b"), fact("a")])]);
        let shared = Support::sum(vec![], [ordered.clone()]);
        assert!(shared.shares_recipe_storage_for_test(&ordered));
        assert_eq!(shared.materialize_for_test(), vec![fact("a"), fact("b")]);
        let sequence = Support::from(vec![fact("b"), fact("a"), fact("b")]);
        let normalized = Support::sum(vec![], [sequence.clone()]);
        assert!(!normalized.shares_recipe_storage_for_test(&sequence));
        assert_eq!(
            sequence.materialize_for_test(),
            vec![fact("b"), fact("a"), fact("b")]
        );
        assert_eq!(
            normalized.materialize_for_test(),
            vec![fact("a"), fact("b")]
        );
    }
    #[test]
    fn concat_preserves_factor_order_and_repeated_factors() {
        let control = Control::unlimited();
        let factor = Support::from(vec![fact("b"), fact("a")]);
        let composed = Support::concat([factor.clone(), factor]);
        assert_eq!(
            composed.materialize(&control).unwrap(),
            vec![fact("b"), fact("a"), fact("b"), fact("a")]
        );
    }
    #[test]
    fn final_root_of_deep_shared_chain_drops_iteratively() {
        const DEPTH: usize = 100_000;
        let mut root = Support::default();
        for _ in 0..DEPTH {
            // sum(empty,[root]) may return the same normalized factor. Concat
            // deliberately keeps a new layer, so this tests a real final-owner chain.
            root = Support::concat([root]);
        }
        let mut depth = 0;
        let mut cursor = &root;
        while let Some(next) = cursor.0.factors.first() {
            assert_eq!(cursor.0.factors.len(), 1);
            depth += 1;
            cursor = next;
        }
        assert_eq!(depth, DEPTH);
        drop(root);
    }
    #[test]
    fn sorted_union_merge_matches_materialize_and_reuses_arc_on_subset() {
        let control = Control::unlimited();
        let base = Support::sum(vec![fact("a"), fact("c"), fact("e")], []);
        let base_flat = base.to_flat_facts(&control).unwrap();
        // 既存要素の重複加算は Arc 共有で短絡される。
        let subset = Support::sum(vec![fact("c")], [base.clone()]);
        let subset_flat = subset.to_flat_facts(&control).unwrap();
        assert_eq!(subset_flat.as_slice(), base_flat.as_slice());
        assert_eq!(subset_flat.as_ptr(), base_flat.as_ptr());

        // 2 つの整列済み union 因子のマージ結果が materialize と完全一致する。
        let left = Support::sum(vec![fact("b")], [base.clone()]);
        let right = Support::sum(vec![fact("d")], [base]);
        let _ = left.to_flat_facts(&control).unwrap();
        let _ = right.to_flat_facts(&control).unwrap();
        let combined = Support::sum(vec![fact("f")], [left, right]);
        let merged = combined.to_flat_facts(&control).unwrap();
        assert_eq!(
            merged.as_slice(),
            combined.materialize(&control).unwrap().as_slice()
        );
        assert_eq!(
            merged.as_slice(),
            &[
                fact("a"),
                fact("b"),
                fact("c"),
                fact("d"),
                fact("e"),
                fact("f")
            ]
        );
    }

    #[test]
    fn same_facts_cancels_shared_union_leaves_and_preserves_raw_order() {
        let control = Control::unlimited();
        let large_shared = Support::sum((0..64).map(|i| fact(&format!("s{i:03}"))).collect(), []);
        let left = Support::sum(vec![fact("x")], [large_shared.clone()]);
        let right = Support::sum(
            vec![],
            [
                left.clone(),
                Support::sum(vec![fact("x")], []),
                large_shared.clone(),
            ],
        );
        assert!(left.same_facts(&right, &control).unwrap());

        // 共有葉に既含の要素を追加しただけの union も一致する。
        let redundant = Support::sum(vec![fact("s010"), fact("x")], [large_shared.clone()]);
        assert!(left.same_facts(&redundant, &control).unwrap());

        // 共有葉にない要素が含まれると不一致になる。
        let extra = Support::sum(vec![fact("x"), fact("y")], [large_shared]);
        assert!(!left.same_facts(&extra, &control).unwrap());

        // 未整列の raw Support::from は順序差を保つ。
        let raw_unsorted = Support::from(vec![fact("b"), fact("a")]);
        let union_sorted = Support::sum(vec![fact("a"), fact("b")], []);
        assert!(!raw_unsorted.same_facts(&union_sorted, &control).unwrap());

        // 16件超の直接因子列でも順序違いの同値・1件違いの不一致を正しく判定する。
        let many: Vec<Support> = (0..24)
            .map(|i| Support::sum(vec![fact(&format!("m{i:02}"))], []))
            .collect();
        let forward = Support::sum(vec![], many.clone());
        let reversed = Support::sum(vec![], many.iter().rev().cloned());
        assert!(forward.same_facts(&reversed, &control).unwrap());
        let mut altered = many;
        altered[23] = Support::sum(vec![fact("m99")], []);
        let different = Support::sum(vec![], altered);
        assert!(!forward.same_facts(&different, &control).unwrap());
    }

    #[test]
    fn same_facts_cancels_large_shared_raw_leaf_without_materializing() {
        let control = Control::unlimited();
        // Raw sorted and raw unsorted leaves (> 32 elements)
        let sorted_leaf = Support::from((0..200).map(|i| fact(&format!("s{i:04}"))).collect::<Vec<_>>());
        let unsorted_leaf = Support::from(
            (0..200)
                .rev()
                .map(|i| fact(&format!("u{i:04}")))
                .collect::<Vec<_>>(),
        );
        let a = Support::sum(vec![fact("x")], [sorted_leaf.clone(), unsorted_leaf.clone()]);
        let b = Support::sum(
            vec![fact("x"), fact("s0100"), fact("u0100")],
            [sorted_leaf.clone(), unsorted_leaf.clone()],
        );
        let c = Support::sum(
            vec![fact("x"), fact("not_in_shared")],
            [sorted_leaf.clone(), unsorted_leaf.clone()],
        );

        let materialized = std::rc::Rc::new(std::cell::Cell::new(0usize));
        let count = materialized.clone();
        crate::observed::data::observe_iterations(move |_, _, phase, _| {
            if phase == "support_materialize" {
                count.set(count.get() + 1);
            }
        });
        assert!(a.same_facts(&b, &control).unwrap());
        assert!(!a.same_facts(&c, &control).unwrap());
        crate::observed::data::clear_iteration_observer();
        assert_eq!(materialized.get(), 0, "must not materialize shared leaves");
    }
}

#[derive(Default)]
struct PtrHasher(u64);

impl Hasher for PtrHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = self.0.rotate_left(5) ^ u64::from(b);
            self.0 = self.0.wrapping_mul(0x517cc1b727220a95);
        }
    }
    fn write_usize(&mut self, i: usize) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95);
    }
}

type PtrMap<K, V> = HashMap<K, V, BuildHasherDefault<PtrHasher>>;
type PtrSet<K> = HashSet<K, BuildHasherDefault<PtrHasher>>;
type OwnSliceMap<'a> = PtrMap<(usize, usize), (&'a Support, &'a [Fact], bool)>;

fn collect_reachable_own_slices<'a>(
    root: &'a Support,
    pruned_roots: Option<&PtrSet<usize>>,
    control: &Control,
) -> Result<OwnSliceMap<'a>, ValidationFailure> {
    let mut pending = vec![root];
    let mut visited: PtrSet<usize> = HashSet::default();
    let mut own_slices: OwnSliceMap<'a> = HashMap::default();
    while let Some(support) = pending.pop() {
        control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(ValidationFailure::Stop)?;
        let id = support.ptr_id();
        if pruned_roots.is_some_and(|pruned| pruned.contains(&id)) {
            continue;
        }
        if !visited.insert(id) {
            continue;
        }
        if !support.0.own.is_empty() {
            let slice = support.0.own.as_slice();
            let sorted = support.own_is_strictly_sorted();
            let key = (slice.as_ptr() as usize, slice.len());
            own_slices
                .entry(key)
                .and_modify(|entry| entry.2 |= sorted)
                .or_insert((support, slice, sorted));
        }
        pending.extend(support.0.factors.iter());
    }
    Ok(own_slices)
}

fn merge_sorted_fact_slices(
    left: &[Fact],
    right: &[Fact],
    control: &Control,
) -> Result<Vec<Fact>, ValidationFailure> {
    let mut out = Vec::with_capacity(left.len().max(right.len()));
    let (mut i, mut j) = (0usize, 0usize);
    while i < left.len() && j < right.len() {
        control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(ValidationFailure::Stop)?;
        match left[i].cmp(&right[j]) {
            std::cmp::Ordering::Less => {
                out.push(left[i].clone());
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push(right[j].clone());
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                out.push(left[i].clone());
                i += 1;
                j += 1;
            }
        }
    }
    for fact in &left[i..] {
        control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(ValidationFailure::Stop)?;
        out.push(fact.clone());
    }
    for fact in &right[j..] {
        control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(ValidationFailure::Stop)?;
        out.push(fact.clone());
    }
    Ok(out)
}

// 診断表示で支持DAG全体を再帰的に展開しない。完全Fact列はwireの明示射影で得る。
impl std::fmt::Debug for Support {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Support")
            .field("own_facts", &self.0.own.len())
            .field("factors", &self.0.factors.len())
            .field("union", &self.0.union)
            .finish()
    }
}
