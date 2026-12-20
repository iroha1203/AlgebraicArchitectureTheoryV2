import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Hidden

/-! # Recognition of the residue-only branch

## Implementation notes

Theorem 21.25. For a generated lattice, test the free coordinates at
the origin and on the finitely many columns. The linearity of the free
projection then covers every lattice element, without assuming that
these columns are independent. A positive test supplies the finite
residue classifier, including when the pivot list is empty.
-/

namespace SHIGURE.Correction.Effective.Data

open Smith IntegerAffineRepair.Obstruction
open scoped Matrix
variable {n p q k : ℕ} (P : Data ℤ n p q k)

/-- Test both the free constant and all homogeneous free columns. -/
def freeVanishes : Bool :=
  decide (free P.D (P.target P.v₀) = 0 ∧ ∀ i, free P.D (P.B *ᵥ P.T.col i) = 0)

/-- The finite generator test is equivalent to the two free conditions
of Theorem 21.25 on the original family. -/
theorem freeVanishes_iff :
    P.freeVanishes = true ↔
      free P.D (P.target P.v₀) = 0 ∧ ∀ u ∈ P.N, free P.D (P.B *ᵥ u) = 0 := by
  rw [freeVanishes, decide_eq_true_eq]
  apply and_congr_right'
  let W := LinearMap.ker ((free P.D).comp P.B.mulVecLin)
  change (∀ i, P.T.col i ∈ W) ↔ P.N ≤ W
  rw [N, Matrix.range_mulVecLin, Submodule.span_le]
  exact ⟨fun h _ ⟨i, e⟩ => e ▸ h i, fun h i => h (Set.mem_range_self i)⟩

/-- No free coordinate of any input is missed by the finite test. -/
theorem freeVanishes_iff_all :
    P.freeVanishes = true ↔ ∀ v ∈ P.F, free P.D (P.target v) = 0 := by
  rw [P.freeVanishes_iff, target, ← free_family_iff]
  constructor
  · intro h v hv
    have e := h (v - P.v₀) hv
    rwa [add_comm P.v₀, sub_add_cancel] at e
  · intro h t ht
    apply h
    change P.v₀ + t - P.v₀ ∈ P.N
    rwa [add_sub_cancel_left]

/-- A positive result both certifies the kernel scan and validates
the actual finite residue answer at every unknown input. -/
theorem freeVanishes_decision (h : P.freeVanishes = true) :
    P.decisionFailure integerStrategy P.integral.residueRows Finset.univ = none ∧
    ∀ v : P.F, P.E.Decision v.val
      (P.integral.residueAnswer (P.integral.residueRows.observe Finset.univ v.val)) := by
  obtain ⟨h₀, hN⟩ := P.freeVanishes_iff.mp h
  exact ⟨P.residueRows_decisionFailure hN, P.integral.residueAnswer_valid h₀ hN⟩

end SHIGURE.Correction.Effective.Data
