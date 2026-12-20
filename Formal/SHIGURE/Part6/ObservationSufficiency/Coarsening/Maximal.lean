import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.TriangleRotation
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Identity
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Naturality

/-!
# 例20.10　三角形の極大安全元の分類と自然な選択の不存在

## Implementation notes

分割を表す二値表すべてを評価する代わりに、同一視された二頂点を取り、
残る第三の頂点の像で分類する。これにより列挙順に依存せず、回転によって
移される極大元をその単独の頂点から特定できる。
-/

namespace SHIGURE.Coarsening.Triangle

/-- 例20.10 の値は一点なので、候補は頂点の対の同一視で決まる。 -/
private theorem candidate_ext {R Q : cycle.Candidate}
    (h : ∀ x y, R.2.proj x = R.2.proj y ↔ Q.2.proj x = Q.2.proj y) : R = Q := by
  apply Prod.ext
  · apply Partition.ext
    intro x y
    have he := Subsingleton.elim x y
    subst y
    exact iff_of_true (R.1.rel.refl' _) (Q.1.rel.refl' _)
  · apply Partition.ext
    intro x y
    exact Partition.proj_eq.symm.trans ((h x y).trans Partition.proj_eq)

/-- 例20.10 の候補の全分類。恒等、全併合、三通りの二頂点併合に尽きる。 -/
theorem classify (R : cycle.Candidate) :
    R = ⊥ ∨ R = ⊤ ∨ ∃ i, R = merge i := by
  by_cases hd : ∃ i j, i ≠ j ∧ R.2.proj i = R.2.proj j
  · obtain ⟨i, j, hn, hij⟩ := hd
    have third : ∀ a b : Fin 3, a ≠ b →
        ∃ k, k ≠ a ∧ k ≠ b ∧ ∀ x, x = a ∨ x = b ∨ x = k := by decide
    obtain ⟨k, _, _, hall⟩ := third i j hn
    have he (x : Fin 3) (hx : x ≠ k) : R.2.proj x = R.2.proj i := by
      rcases hall x with rfl | rfl | h
      · rfl
      · exact hij.symm
      · exact (hx h).elim
    by_cases hc : R.2.proj k = R.2.proj i
    · have hu (x : Fin 3) : R.2.proj x = R.2.proj i := by
        by_cases h : x = k
        · exact h.symm ▸ hc
        · exact he x h
      exact Or.inr (Or.inl (candidate_ext fun x y =>
        iff_of_true ((hu x).trans (hu y).symm) (Partition.top_proj x y)))
    · refine Or.inr (Or.inr ⟨k, candidate_ext fun x y => ?_⟩)
      rw [merge_proj]
      by_cases hx : x = k
      · subst x
        by_cases hy : y = k
        · subst y
          exact iff_of_true rfl Iff.rfl
        · exact iff_of_false (fun h => hc (h.trans (he y hy))) (fun h => hy (h.mp rfl))
      · by_cases hy : y = k
        · subst y
          exact iff_of_false (fun h => hc (h.symm.trans (he x hx))) (fun h => hx (h.mpr rfl))
        · exact iff_of_true ((he x hx).trans (he y hy).symm) (iff_of_false hx hy)
  · refine Or.inl (candidate_ext fun x y => ?_)
    have hi : R.2.proj x = R.2.proj y ↔ x = y :=
      ⟨fun h => Classical.byContradiction fun hn => hd ⟨x, y, hn, h⟩, congrArg R.2.proj⟩
    exact hi.trans Partition.bot_injective.eq_iff.symm

/-- 例20.10 の任意の二頂点併合は極大安全元。 -/
theorem merge_maximal (i : Fin 3) : Maximal cycle.Safe (merge i) := by
  refine ⟨merge_safe i, ?_⟩
  intro R h hle
  rcases classify R with rfl | rfl | ⟨j, rfl⟩
  · exact bot_le
  · exact (top_not_safe h).elim
  · exact (merge_le_iff j i).mpr ((merge_le_iff i j).mp hle).symm

/-- 例20.10 の恒等分割は安全だが極大でない。 -/
theorem bot_not_maximal : ¬ Maximal cycle.Safe ⊥ := by
  intro h
  have he := (cycle.le_iff.mp (h.2 merge_two_safe bot_le)).2 0 1
    (Partition.proj_eq.mp merge_two.1)
  exact (by decide : (0 : Fin 3) ≠ 1) he

/-- 例20.10 の極大安全元をちょうど三つの併合で一意に表示する。 -/
theorem maximal_iff (R : cycle.Candidate) :
    Maximal cycle.Safe R ↔ ∃! i, R = merge i := by
  constructor
  · intro h
    rcases classify R with rfl | rfl | ⟨i, rfl⟩
    · exact (bot_not_maximal h).elim
    · exact (top_not_safe h.1).elim
    · exact ⟨i, rfl, fun j he => merge_injective he.symm⟩
  · rintro ⟨i, rfl, _⟩
    exact merge_maximal i

/-- 例20.10 の極大安全元はどれも回転で移されるため固定条件に反する。 -/
theorem not_fixed {R : cycle.Candidate} (h : Maximal cycle.Safe R) : ¬ cycle.Fixed R := by
  obtain ⟨i, rfl, _⟩ := (maximal_iff R).mp h
  exact fun ha => rotate_moves i (ha rotate)

/-- 例20.10。極大安全元が存在しても、すべての同型に関する自然な選択は存在しない。 -/
theorem not_choosable : ¬ cycle.Choosable := by
  intro h
  obtain ⟨R, hm, hf⟩ := cycle.choosable_iff.mp h
  exact not_fixed hm hf

end SHIGURE.Coarsening.Triangle
