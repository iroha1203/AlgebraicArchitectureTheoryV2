import Formal.SHIGURE.Part6.RepairObservation.Charts.Chosen
import Formal.SHIGURE.Part6.RepairObservation.Charts.Nilpotent

/-! # A first-order coefficient outside the selected pivot

## Implementation notes

In the one-row matrix [1 ε] the rank-one chart is the whole base.
Imposing every vanishing test from the residue field would also kill ε.
This example checks that the regular formulas retain the extra direction
permitted by the determinantal equations in Proposition 21.13.
-/

namespace SHIGURE.RepairCharts.ThickPoint

open Matrix DualNumber

/-- Vary the second column in the square-zero direction. -/
def moving (k : Type*) [Field k] : Matrix Unit Bool k[ε] :=
  Matrix.of fun _ j => if j then ε else 1

/-- Use the first column as a pivot for all specializations. -/
def firstColumn : Pivot Unit Bool 1 := ⟨fun _ => (), fun _ => false⟩

/-- The selected determinant is one and every two-row minor vanishes. -/
theorem moving_valid (k : Type*) [Field k] : firstColumn.Valid (moving k) := by
  constructor
  · rw [det_fin_one]
    exact isUnit_one
  · intro i j
    exact det_zero_of_row_eq (show (0 : Fin 2) ≠ 1 by decide) rfl

/-- The full rank chart retains the identity of the dual numbers,
although the complete pointwise pattern cannot lift to that map. -/
theorem chosen_not_all {k : Type*} [Field k] (t : PrimeSpectrum k[ε]) :
    Realizes (firstColumn.conditions (moving k)) t (RingHom.id k[ε]) ∧
      ¬ Realizes (tests (moving k)) t (RingHom.id k[ε]) := by
  have hp : firstColumn.Valid (fiber (moving k) t) :=
    (moving_valid k).map (algebraMap k[ε] t.asIdeal.ResidueField)
  refine ⟨(pivot_iff hp).mpr ((moving_valid k).map _), ?_⟩
  intro h
  let q : Pivot Unit Bool 1 := ⟨fun _ => (), fun _ => true⟩
  have hx := det_mem_tests (moving k) q (Nat.succ_le_succ (Nat.zero_le _))
  rw [det_fin_one] at hx
  exact eps_ne_zero (h.zero ε hx ((mem_prime t ε).mpr fst_eps))

end SHIGURE.RepairCharts.ThickPoint
