import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Canonical
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Maximal
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Interval
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Support

/-!
# 例20.10　有限計算の出力と反証

## Implementation notes

分割の分類と比較の巡回和を有限判定の完全性に適用する。全二値表を定義展開して
計算する方法では、失敗した検査がどの同型で反証されるかは読み取れない。
-/

namespace SHIGURE.Coarsening

namespace Triangle

/-- 例20.10 の三辺の和は始点を変えても不変。 -/
theorem cyclic_sum (i : Fin 3) (x : fine.E → ℚ) :
    x (side 0) + x (side 1) + x (side 2) =
      x (side i) + x (side (rotation i)) + x (side (rotation (rotation i))) := by
  have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl
  · rfl
  · change _ = x (side 1) + x (side 2) + x (side 0)
    ac_rfl
  · change _ = x (side 2) + x (side 0) + x (side 1)
    ac_rfl

/-- 例20.10 の各併合で実際の商辺二本を指定し、式 (20.4) が二辺の和を保つことを示す。 -/
theorem merge_sum (i : Fin 3) :
    let K := (cycle.quotient (merge i)).graph Set.univ
    ∃ e f : K.E, e ≠ f ∧ (∀ b, b = e ∨ b = f) ∧
      ∀ z : K.E → ℚ, finePeriod (cycle.compareH1 (merge i) Set.univ (classOf K z)) = z e + z f := by
  let q := (merge i).2.proj
  let N := cycle.quotient (merge i)
  let m := cycle.visibleMap (merge i) Set.univ
  obtain ⟨hne, hv, he⟩ := merge_graph i
  let e : (N.graph Set.univ).E :=
    ⟨⟨(q i, q (rotation i)), (he _ _).mpr hne⟩, (merge i).1.proj (),
      ⟨cycle.maps_support _ (v := i) trivial, cycle.maps_support _ (v := rotation i) trivial⟩,
      trivial⟩
  let f : (N.graph Set.univ).E :=
    ⟨⟨(q (rotation i), q i), (he _ _).mpr hne.symm⟩, (merge i).1.proj (),
      ⟨cycle.maps_support _ (v := rotation i) trivial, cycle.maps_support _ (v := i) trivial⟩,
      trivial⟩
  refine ⟨e, f, fun h => hne (congrArg (fun b => b.val.val.1) h), ?_, ?_⟩
  · intro b
    have h : b.val.val.1 ≠ b.val.val.2 := b.val.property.1
    rcases hv b.val.val.1 with hs | hs <;> rcases hv b.val.val.2 with ht | ht
    · exact (h (hs.trans ht.symm)).elim
    · exact Or.inl (N.edge_ext _ hs ht)
    · exact Or.inr (N.edge_ext _ hs ht)
    · exact (h (hs.trans ht.symm)).elim
  · intro z
    have hq' : ∀ j : Fin 3, rotation j = j ↔ rotation (rotation j) = j := by decide
    have hq : q (rotation i) = q (rotation (rotation i)) :=
      (merge_proj i _ _).mpr (hq' i)
    have hr : ∀ j : Fin 3, rotation (rotation (rotation j)) = j := by decide
    have hi : m.e (side i) = some e := (cycle.visibleMap_some _ _ _ _).mpr ⟨rfl, rfl⟩
    have hj : m.e (side (rotation i)) = none := (cycle.visibleMap_none _ _ _).mpr hq
    have hk : m.e (side (rotation (rotation i))) = some f :=
      (cycle.visibleMap_some _ _ _ _).mpr ⟨hq.symm, congrArg q (hr i)⟩
    change pullEdge m z (side 0) + pullEdge m z (side 1) + pullEdge m z (side 2) = _
    rw [cyclic_sum i]
    simp only [pullEdge_apply, hi, hj, hk, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, add_zero]

/-- 例20.10 で構成20.8 の列挙が返す極大安全元は二頂点の各併合。 -/
theorem maximalCandidates_eq_image : cycle.maximalCandidates = Finset.univ.image merge := by
  ext R
  rw [cycle.mem_maximalCandidates, Finset.mem_image]
  constructor
  · intro hm
    obtain ⟨i, rfl, _⟩ := (maximal_iff R).mp hm
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · rintro ⟨i, _, rfl⟩
    exact merge_maximal i

/-- 例20.10 の三通りは候補表の異なる三要素。 -/
theorem maximalCandidates_card : cycle.maximalCandidates.card = 3 := by
  rw [maximalCandidates_eq_image, Finset.card_image_of_injective _ merge_injective,
    Finset.card_univ, Fintype.card_fin]

/-- 例20.10 で構成20.8 の全併合の検査には反証となる支持範囲がある。 -/
theorem failures_top : (cycle.failures ⊤).Nonempty :=
  (cycle.failures_nonempty _).mpr top_not_safe

/-- 例20.10 のどの二頂点併合にも失敗範囲がない。 -/
theorem failures_merge (i : Fin 3) : cycle.failures (merge i) = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty, cycle.failures_nonempty]
  exact not_not.mpr (merge_safe i)

/-- 例20.10 では各極大安全元を動かす回転が反証表に出力される。 -/
theorem rotation_refutes (i : Fin 3) : (merge i, rotate) ∈ cycle.refutations :=
  (cycle.mem_refutations _ _).mpr ⟨merge_maximal i, rotate_moves i⟩

/-- 例20.10 の固定元表は空。 -/
theorem fixedCandidates_eq_empty : cycle.fixedCandidates = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty, cycle.fixedCandidates_nonempty]
  exact not_choosable

/-- 例20.10 の三角形に対する定理20.9 の計算結果は反証表。 -/
theorem solve_eq_refutations :
    cycle.solve [()] [0, 1, 2] (by decide) (by decide) = .inr cycle.refutations := by
  unfold Table.solve
  split
  · next R h =>
      obtain ⟨hm, hf⟩ := cycle.select_some _ _ _ _ h
      exact (not_fixed hm hf).elim
  · rfl

/-- 例20.10 の三角形は行順のない入力としても同じ反証表を返す。 -/
theorem solveCanonical_eq_refutations : cycle.solveCanonical = .inr cycle.refutations := by
  unfold Table.solveCanonical
  split
  · next h => exact (not_choosable (cycle.fixedCandidates_nonempty.mp h)).elim
  · rfl

end Triangle

namespace Interval

/-- 例20.10 の対照例では全併合が固定元表にただ一つ含まれる。 -/
theorem fixedCandidates_eq_singleton : segment.fixedCandidates = {⊤} := by
  ext R
  rw [segment.mem_fixedCandidates, Finset.mem_singleton, maximal_iff]
  exact ⟨And.left, fun e => ⟨e, e.symm ▸ top_fixed⟩⟩

/-- 例20.10 の対照例では極大安全元を動かす自己同型が無い。 -/
theorem refutations_eq_empty : segment.refutations = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨R, a⟩ h
  obtain ⟨hm, ha⟩ := (segment.mem_refutations _ _).mp h
  obtain rfl := (maximal_iff R).mp hm
  exact ha (top_fixed a)

/-- 例20.10 の対照例で定理20.9 の選択が生成する値は全併合。 -/
theorem select_eq_top :
    segment.select [()] [false, true] (by decide) (by decide) = some ⊤ := by
  cases h : segment.select [()] [false, true] (by decide) (by decide) with
  | none => exact ((segment.select_none_iff _ _ _ _).mp h choosable).elim
  | some R => exact congrArg some ((maximal_iff R).mp (segment.select_some _ _ _ _ h).1)

/-- 例20.10 の対照例で定理20.9 の計算は自然切断を実際に返す。 -/
theorem solve_eq_section :
    ∃ s, segment.solve [()] [false, true] (by decide) (by decide) = .inl s ∧
      (s.val ⟨segment, ⟨Table.Iso.refl segment⟩⟩).val = ⊤ := by
  obtain ⟨s, hs⟩ := (segment.solve_iff [()] [false, true] (by decide) (by decide)).mpr choosable
  exact ⟨s, hs, Option.some.inj ((segment.solve_section _ _ _ _ hs).symm.trans select_eq_top)⟩

/-- 例20.10 の対照例は行順なしでも全併合とそれを延長する自然切断を返す。 -/
theorem solveCanonical_eq_top : ∃ s, segment.solveCanonical = .inl (⊤, s) := by
  obtain ⟨R, s, hs⟩ := segment.solveCanonical_iff.mpr choosable
  obtain rfl := (maximal_iff R).mp (segment.solveCanonical_success hs).1
  exact ⟨s, hs⟩

end Interval

namespace Separated

/-- 定理20.9 の groupoid の同型類への所属と非所属。後者は reading の値の個数が異なる。 -/
theorem components : component table table ∧ ¬ component table Interval.segment := by
  refine ⟨⟨Table.Iso.refl table⟩, ?_⟩
  rintro ⟨a⟩
  exact Bool.false_ne_true (Table.Iso.t a |>.injective (Subsingleton.elim _ _))

end Separated

end SHIGURE.Coarsening
