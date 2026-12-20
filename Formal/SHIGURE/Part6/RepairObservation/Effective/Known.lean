import Formal.SHIGURE.Part6.RepairObservation.Effective.Data
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.FieldPivot
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Generators

/-! # Reducing a known-information fiber to an affine family

Proposition 21.9, first stage.

## Implementation notes

Elimination of the known rows is performed before the solvable-anchor
test. The returned affine data have the same correction equation and
the translated kernel of L as input family. The origin need not itself
be a solvable input.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith
universe r
variable {K : Type r} [Field K] [DecidableEq K] {n p q l : ℕ}
variable (D : Mat K q p) (B : Mat K q n) (b : Fin q → K)
variable (L : Mat K l n) (s : Fin l → K)

/-- Eliminate the known rows, keeping all remaining degrees of freedom. -/
def known : Option (Data K n p q (n - (fieldForm L).diag.rank)) :=
  ((fieldForm L).solve s).map fun v => ⟨D, B, b, v, (fieldForm L).kernelMatrix⟩

/-- The first failure is precisely emptiness of the known-information fiber. -/
theorem known_none_iff : known D B b L s = none ↔ ¬ ∃ v, L *ᵥ v = s := by
  rw [known, Option.map_eq_none_iff, Form.solve_none_iff]

/-- The computed affine data recover all the given matrices and the
exact direction module and input set of the known fiber. -/
theorem known_some {P} (h : known D B b L s = some P) :
    P.D = D ∧ P.B = B ∧ P.b = b ∧ P.N = LinearMap.ker L.mulVecLin ∧
      P.F = {v | L *ᵥ v = s} := by
  obtain ⟨v₀, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · ext u
    exact ((fieldForm L).kernelMatrix_iff u).symm
  · ext v
    rw [Data.mem_F_iff]
    exact ((fieldForm L).affine_iff s ((fieldForm L).solve_some s hv) v).symm

/-- The known rows are satisfied at the computed origin and the columns
are precisely the free columns of the computed change of variables. -/
theorem known_coordinates {P} (h : known D B b L s = some P) :
    L *ᵥ P.v₀ = s ∧ P.T = (fieldForm L).kernelMatrix := by
  obtain ⟨v₀, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨(fieldForm L).solve_some _ hv, rfl⟩

/-- The effective correction equation agrees with the original one. -/
theorem known_equation {P} (h : known D B b L s = some P) :
    P.E = (⟨D.mulVecLin, B.mulVecLin, b⟩ :
      Correction K (Fin n → K) (Fin p → K) (Fin q → K)) := by
  obtain ⟨v₀, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

end SHIGURE.Correction.Effective
