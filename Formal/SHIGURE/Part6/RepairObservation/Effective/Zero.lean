import Formal.SHIGURE.Part6.RepairObservation.Effective.Failure

/-! # Empty inputs and uniform failure are different branches

Boundary tests for Proposition 21.9.

## Implementation notes

The known equation 0 = 1 has no input. Replacing that row with an
identity row fixing v = 0 gives exactly one input. The correction
equation is still 0 = 1. The two branches produce dual evidence for
different systems.
-/

namespace SHIGURE.Correction.Effective.Zero

open Matrix Smith
universe r
variable (K : Type r) [Field K] [DecidableEq K]

/-- The first elimination fails on the zero row with target one. -/
theorem empty :
    known (0 : Mat K 1 1) (0 : Mat K 1 1) 1 (0 : Mat K 1 1) 1 = none := by
  rw [known_none_iff]
  rintro ⟨v, hv⟩
  rw [Matrix.zero_mulVec] at hv
  exact zero_ne_one (congrFun hv 0)

/-- The failed first step produces a dual certificate for the known row. -/
theorem empty_dual :
    ∃ ψ, dual (0 : Mat K 1 1) 1 = some ψ ∧
      ψ.comp (0 : Mat K 1 1).mulVecLin = 0 ∧ ψ 1 ≠ 0 :=
  known_dual _ _ _ _ _ (empty K)

/-- With the identity known row, the first test succeeds and the
second fails on the original correction equation for the only input. -/
theorem uniform :
    ∃ P, known (0 : Mat K 1 1) (0 : Mat K 1 1) 1 (1 : Mat K 1 1) 0 = some P ∧
      0 ∈ P.F ∧ P.anchor (fieldStrategy K) = none := by
  cases h : known (0 : Mat K 1 1) (0 : Mat K 1 1) 1 (1 : Mat K 1 1) 0 with
  | none =>
    exact ((known_none_iff _ _ _ _ _).mp h ⟨0, Matrix.mulVec_zero _⟩).elim
  | some P =>
    refine ⟨P, rfl, ?_, (known_anchor_none_iff _ _ _ _ _ h).mpr ?_⟩
    · rw [(known_some _ _ _ _ _ h).2.2.2.2]
      exact Matrix.mulVec_zero _
    · rintro ⟨v, _, x, hx⟩
      rw [Matrix.zero_mulVec, Matrix.zero_mulVec, sub_zero] at hx
      exact zero_ne_one (congrFun hx 0)

/-- The second failure is certified at a genuinely present input. -/
theorem uniform_dual :
    ∃ P, known (0 : Mat K 1 1) (0 : Mat K 1 1) 1 (1 : Mat K 1 1) 0 = some P ∧
      0 ∈ P.F ∧ P.E.Valid 0 none ∧
      ∃ ψ, dual P.joint (P.target P.v₀) = some ψ ∧ ψ.comp P.E.D = 0 ∧ ψ (P.E.rhs 0) ≠ 0 := by
  obtain ⟨P, h, h₀, hf⟩ := uniform K
  obtain ⟨ψ, he, hz, hn⟩ := P.anchor_dual hf
  exact ⟨P, h, h₀, (P.uniform_failure _ hf _ h₀).2, ψ, he, hz, hn 0 h₀⟩

end SHIGURE.Correction.Effective.Zero
