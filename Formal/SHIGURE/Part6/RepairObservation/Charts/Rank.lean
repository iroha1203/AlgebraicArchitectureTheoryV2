import Formal.SHIGURE.Part6.RepairObservation.Charts.Blocks
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The augmented and vertically stacked rank tests of Theorem 21.12

## Implementation notes

Adjoining a column enlarges the actual column span. Stacking rows shrinks
the kernel on the common input space. Equality of finite dimensions in these
two inclusions yields the two criteria without choosing any solution.
-/

namespace SHIGURE.RepairCharts

open Matrix LinearMap Module

variable {I : Type*} {N : Type*} {P : Type*} {H : Type*} {J : Type*}
variable {k : Type*} [Field k] [Fintype N]

/-- Theorem 21.12, consistency is exactly equality of ranks upon
adjoining the right hand side. This includes empty rows and columns. -/
theorem solvable_iff_rank (A : Matrix I N k) (b : I → k) :
    (∃ x, A *ᵥ x = b) ↔ A.rank = (augment A b).rank := by
  let U := LinearMap.range A.mulVecLin
  let V := LinearMap.range (augment A b).mulVecLin
  have hincl : U ≤ V := by
    dsimp [U, V]
    rw [range_mulVecLin, range_mulVecLin]
    exact Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩)
  have hb : b ∈ V := by
    dsimp [V]
    rw [range_mulVecLin]
    exact Submodule.subset_span ⟨Sum.inr (), rfl⟩
  change b ∈ U ↔ finrank k U = finrank k V
  constructor
  · intro h
    have hv : V ≤ U := by
      dsimp [V]
      rw [range_mulVecLin]
      apply Submodule.span_le.mpr
      rintro _ ⟨j | j, rfl⟩
      · dsimp [U]
        rw [range_mulVecLin]
        exact Submodule.subset_span ⟨j, rfl⟩
      · exact h
    rw [le_antisymm hincl hv]
  · intro h
    rw [Submodule.eq_of_le_of_finrank_eq hincl h]
    exact hb

/-- Theorem 21.12, a block of added rows contributes no rank precisely
when it vanishes on the kernel of the original rows. -/
theorem stacked_rank (A : Matrix I N k) (B : Matrix P N k) :
    (∀ w, A *ᵥ w = 0 → B *ᵥ w = 0) ↔ (fromRows A B).rank = A.rank := by
  let U := LinearMap.ker A.mulVecLin
  let V := LinearMap.ker (fromRows A B).mulVecLin
  have incl : V ≤ U := fun w hw => ((stack_zero A B w).mp hw).1
  have a : A.rank + finrank k U = finrank k (N → k) :=
    A.mulVecLin.finrank_range_add_finrank_ker
  have b : (fromRows A B).rank + finrank k V = finrank k (N → k) :=
    (fromRows A B).mulVecLin.finrank_range_add_finrank_ker
  constructor
  · intro h
    have e : U = V := le_antisymm
      (fun w hw => (stack_zero A B w).mpr ⟨hw, h w hw⟩) incl
    rw [e] at a
    exact Nat.add_right_cancel (b.trans a.symm)
  · intro h w hw
    rw [h] at b
    have e : V = U := Submodule.eq_of_le_of_finrank_eq incl
      (Nat.add_left_cancel (b.trans a.symm))
    exact ((stack_zero A B w).mp (show w ∈ V from e.symm ▸ (show w ∈ U from hw))).2

namespace Equations

variable (E : Equations k I N P H J)

/-- The first augmented test of Theorem 21.12 detects a nonempty
known input fiber, independently of the scope and its differential. -/
theorem hasInput_iff :
    (∃ v, E.L *ᵥ v = E.s) ↔ E.L.rank = (augment E.L E.s).rank :=
  solvable_iff_rank _ _

/-- The second augmented test of Theorem 21.12 detects the existence
of a correctable input together with a correction at this scope. -/
theorem hasSolution_iff [Fintype H] :
    (∃ v h, E.L *ᵥ v = E.s ∧ E.D *ᵥ h = E.b + E.B *ᵥ v) ↔
      E.M.rank = (augment E.M E.c).rank :=
  E.simultaneous_iff.trans (solvable_iff_rank _ _)

/-- Equation (21.11), the numerical correction kernel condition. -/
theorem numerical_iff :
    (∀ w, E.L *ᵥ w = 0 → E.O *ᵥ w = 0 → E.B *ᵥ w = 0) ↔
      (fromRows E.Q E.B).rank = E.Q.rank := by
  rw [← stacked_rank]
  simp only [E.Q_zero, and_imp]

end Equations

end SHIGURE.RepairCharts
