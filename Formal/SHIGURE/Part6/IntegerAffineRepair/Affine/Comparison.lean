import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Group
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Observed
import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Kernel

/-! # From generated lattices to arbitrary subgroups

Setting 21.22 and Theorems 21.23 and 21.25.

## Implementation notes

Forgetting a generator matrix preserves the actual input and output
types. This makes the equivalence of each finite test to the existence
of an image decoder a direct application of the two kernel conditions.
The order of the question indices is used only by the finite solver.
-/

namespace SHIGURE.Correction.Effective.Data

open Query Query.Decision Smith
variable {n p q k : ℕ} (P : Data ℤ n p q k)

/-- Regard the columns of the chosen lattice presentation only through
their full integral image in the input module. -/
def integral : Integral.Data n p q :=
  ⟨P.D, P.B, P.b, P.v₀, P.N.toAddSubgroup⟩

/-- Forgetting the presentation leaves the coefficient maps and hence
the validity relation of the finite solver unchanged. -/
theorem integral_E : P.integral.E = P.E := rfl

/-- The direction module is recovered, including for dependent columns. -/
theorem integral_N : P.integral.N.toIntSubmodule = P.N :=
  Submodule.toAddSubgroup_toIntSubmodule _

/-- The actual translated subgroup is exactly the solver's input set. -/
theorem integral_F : P.integral.F = P.F := rfl

variable {J : Type*} (O : Rows ℤ J n) (s : Finset J)

/-- For each input, the tuple of observed replies in the finite matrix
system is the actual product of the individual history questions. -/
theorem observed_ask (v : P.F) :
    O.observe s v.val = observe (fun j (x : P.F) => O.ask j x.val) (s : Set J) v := by
  rw [O.observe_eq_readings]
  exact Integral.readings_eq_observe O.ask P.F s v

variable [LinearOrder J]

/-- Theorems 21.23 and 21.25. At a family containing a feasible input,
the decision scan succeeds exactly when a Boolean decoder on the
actual image of the mixed integer and residue observation exists. -/
theorem decisionFailure_iff_selects (hs : ∃ v ∈ P.F, P.E.Solvable v) :
    P.decisionFailure integerStrategy O s = none ↔
      Selects (fun v : P.F => O.observe s v.val) (fun v => P.E.Decision v.val) := by
  obtain ⟨v, hv, sol⟩ := hs
  rw [P.decisionFailure_iff_observe]
  exact (P.integral.decision_iff (x := ⟨v, hv⟩) (O.observe s) sol).symm

/-- For numerical outputs the scan and the existence of an image
decoder agree with no uniqueness or independence of corrections. -/
theorem numericalFailure_iff_selects (hs : ∃ v ∈ P.F, P.E.Solvable v) :
    P.numericalFailure integerStrategy O s = none ↔
      Selects (fun v : P.F => O.observe s v.val) (fun v => P.E.Valid v.val) := by
  obtain ⟨v, hv, sol⟩ := hs
  rw [P.numericalFailure_iff_observe]
  exact (P.integral.numerical_iff (x := ⟨v, hv⟩) (O.observe s) sol).symm

end SHIGURE.Correction.Effective.Data
