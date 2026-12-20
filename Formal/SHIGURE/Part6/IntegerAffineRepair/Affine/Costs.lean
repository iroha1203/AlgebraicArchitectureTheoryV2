import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Group
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Observed
import Formal.SHIGURE.Part6.RepairObservation.Linear.Weighted

/-! # Weighted optimality of the integral kernel tests

Theorem 21.23. Deterministic history rules are charged for every
question, even when several different indices have the same answer
or when the same index is queried more than once.

## Implementation notes

The product homomorphism gives the subgroup criterion on a static set.
The weighted affine theorem compares such sets to unrestricted procedures
over the canonical integer modules on the answer groups. A finite menu
gives an attained optimum whenever there is a sufficient set. The static
and adaptive equality also treats unbounded menus via infima.
-/

namespace SHIGURE.Correction.Integral.Data

open Query Query.Decision
open scoped NNReal ENNReal

variable {n p q : ℕ} (P : Data n p q) {J : Type*}
  {A : J → Type*} [∀ j, AddCommGroup (A j)] (Q : ∀ j, (Fin n → ℤ) →+ A j)
  (c : J → ℝ≥0) {x : P.F} (sol : P.E.Solvable x.val)

local notation "𝒬" => (fun j (v : P.F) => Q j (Subtype.val v))
local notation "δ" => (fun v : P.F => P.E.Decision (Subtype.val v))
local notation "ν" => (fun v : P.F => P.E.Valid (Subtype.val v))

include sol in
/-- Theorem 21.23 for the Boolean output. The minimum is over precisely
the finite selections satisfying the first containment of (21.15). -/
theorem decision_cost :
    staticCost 𝒬 δ c = adaptiveCost 𝒬 δ c ∧
      adaptiveCost 𝒬 δ c = minCost c (fun s : Finset J =>
        (P.N ⊓ (readings Q s).ker).map P.B.mulVecLin.toAddMonoidHom ≤
          P.D.mulVecLin.toAddMonoidHom.range) := by
  have e := P.E.decision_staticCost (fun j => (Q j).toIntLinearMap) c P.shape
  exact ⟨e, e.symm.trans (staticCost_eq_minCost 𝒬 δ c _ fun s =>
    P.decision_iff (readings Q s) sol)⟩

include sol in
/-- Theorem 21.23 for concrete outputs. A single successful vector
forces the stronger condition before projection to the cokernel. -/
theorem numerical_cost :
    staticCost 𝒬 ν c = adaptiveCost 𝒬 ν c ∧
      adaptiveCost 𝒬 ν c = minCost c (fun s : Finset J =>
        P.N ⊓ (readings Q s).ker ≤ P.B.mulVecLin.toAddMonoidHom.ker) := by
  have e := P.E.numerical_staticCost (fun j => (Q j).toIntLinearMap) c P.shape
  exact ⟨e, e.symm.trans (staticCost_eq_minCost 𝒬 ν c _ fun s =>
    P.numerical_iff (readings Q s) sol)⟩

/-- Theorem 21.23. No finite family of observations suffices for a
decision precisely when even adaptive querying has infinite cost. -/
theorem decision_cost_top :
    adaptiveCost 𝒬 δ c = ∞ ↔
      ¬ ∃ s : Finset J, Selects (observe 𝒬 (s : Set J)) δ := by
  have e : staticCost 𝒬 δ c = adaptiveCost 𝒬 δ c :=
    P.E.decision_staticCost (fun j => (Q j).toIntLinearMap) c P.shape
  rw [← e]
  exact minCost_eq_top_iff

/-- The corresponding criterion for absence of a numerical decoder. -/
theorem numerical_cost_top :
    adaptiveCost 𝒬 ν c = ∞ ↔
      ¬ ∃ s : Finset J, Selects (observe 𝒬 (s : Set J)) ν := by
  have e : staticCost 𝒬 ν c = adaptiveCost 𝒬 ν c :=
    P.E.numerical_staticCost (fun j => (Q j).toIntLinearMap) c P.shape
  rw [← e]
  exact minCost_eq_top_iff

/-- A finite-valued decision optimum is attained by a correct rule
with the finite menu of Theorem 21.23. -/
theorem decision_attained [Finite J] (h : adaptiveCost 𝒬 δ c ≠ ∞) :
    ∃ r, Correct 𝒬 δ r ∧ worstCost 𝒬 r c = adaptiveCost 𝒬 δ c := by
  have feasible := not_not.mp (mt (P.decision_cost_top Q c).mpr h)
  exact exists_optimal_cost (fun _ hs => hs)
    (P.E.decision_staticCost (fun j => (Q j).toIntLinearMap) c P.shape).symm feasible

/-- A finite-valued numerical optimum is attained on the same menu,
including when the correct procedure immediately returns failure. -/
theorem numerical_attained [Finite J] (h : adaptiveCost 𝒬 ν c ≠ ∞) :
    ∃ r, Correct 𝒬 ν r ∧ worstCost 𝒬 r c = adaptiveCost 𝒬 ν c := by
  have feasible := not_not.mp (mt (P.numerical_cost_top Q c).mpr h)
  exact exists_optimal_cost (fun _ hs => hs)
    (P.E.numerical_staticCost (fun j => (Q j).toIntLinearMap) c P.shape).symm feasible

/-- Theorem 21.23 in the absence of a feasible point. All four values
are zero without imposing either kernel condition. -/
theorem impossible_costs (bad : ∀ x : P.F, ¬ P.E.Solvable x.val) :
    staticCost 𝒬 δ c = 0 ∧ adaptiveCost 𝒬 δ c = 0 ∧
    staticCost 𝒬 ν c = 0 ∧ adaptiveCost 𝒬 ν c = 0 := by
  let Q' := fun j => (Q j).toIntLinearMap
  obtain ⟨d, f⟩ := P.E.impossible_costs Q' c bad
  exact ⟨(P.E.decision_staticCost Q' c P.shape).trans d, d,
    (P.E.numerical_staticCost Q' c P.shape).trans f, f⟩

end SHIGURE.Correction.Integral.Data
