import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Values
import Formal.SHIGURE.Part5.Diagnostics.GlueDegree

/-!
# 例20.15　第一領域の微分と第二領域の零延長

## Implementation notes

第一領域では b₋₁ の両端で値が零となり、a₀ で差が 1 となる。
第二領域には a₀ が存在しない。この二つの計算を和集合の同じ
一点支持コチェインの二制限として記述する。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic Diagnostic.Gluing
universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 の持ち上げの第一成分の微分。 -/
theorem first_derivative (e : ((leftArea k).cells ()).E) :
    ((leftArea k).cells ()).d0 Λ (sideX k Λ ()) e =
      if e.val.val = (0, false) then 1 else 0 := by
  rw [Cells.d0_apply]
  obtain ⟨e, he⟩ := e
  rcases edge_cases e with ⟨i, h, rfl⟩ | ⟨i, rfl⟩
  · change spike k Λ (w i) - spike k Λ (v i) = if (i, false) = (0, false) then 1 else 0
    simp [spike, v, w]
  · obtain ⟨s, ⟨hs, ha⟩, _⟩ := he
    have hi : i = -1 :=
      eq_neg_of_add_eq_zero_left ((visible_b (leftSet k) i true).mp ⟨s, hs, ha⟩)
    subst i
    change spike k Λ (v (-1 + 1)) - spike k Λ (w (-1)) =
      if ((-1 : C k), true) = (0, false) then 1 else 0
    simp [spike, v, w]

/-- 例20.15 の第二領域に a₀ が無いこと。 -/
theorem second_excludes (e : ((rightArea k).cells ()).E) : e.val.val ≠ (0, false) := by
  obtain ⟨e, he⟩ := e
  intro h
  have heq : e = a (0 : C k) (Or.inl rfl) := Subtype.ext h
  subst e
  obtain ⟨s, ⟨hs, hb⟩, _⟩ := he
  exact ((visible_a (rightSet k) 0 (Or.inl rfl)).mp ⟨s, hs, hb⟩) rfl

/-- 例20.15 の和集合の一点支持コチェインは両側の微分に制限される。 -/
theorem pulse_diagonal :
    diagonal (fineArea k).support.e (leftFiber k) (rightFiber k) (fineArea k).values Λ
        (unionPulse k Λ) = (Family.d0 (leftArea k).cells Λ (sideX k Λ), 0) := by
  apply Prod.ext
  · funext l e
    exact (first_derivative k Λ e).symm
  · funext l e
    exact if_neg (second_excludes k e)

end
end SHIGURE.LawSupport.Cycle
