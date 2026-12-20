import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Reply

/-! # Hidden directions for the actual observation homomorphism

Equation (21.15) and Theorem 21.25.

## Implementation notes

The kernel belongs to the original integer module with its ordinary
scalar action. Multiplication by each modulus only appears when solving
the lifted equations. Agreement with an exact vector of row values is
equivalent to agreement with its actual residue readings.
-/

namespace SHIGURE.Correction.Effective

open Matrix
universe j
variable {J : Type j} {n p q k : ℕ}

namespace Rows

variable (O : Rows ℤ J n) (S : Finset J)

/-- The actual additive kernel is defined by the homogeneous divisibility tests. -/
theorem observe_zero_iff (u : Fin n → ℤ) :
    O.observe S u = 0 ↔ O.Silent S u := by
  constructor
  · intro h j hj
    exact (O.ask_zero_iff j u).mp (congrFun h ⟨j, hj⟩)
  · intro h
    exact funext fun j => (O.ask_zero_iff _ u).mpr (h j.val j.property)

/-- Exact values of the raw rows may be used as lifts for comparison
with any other input, with no bounds or normalization assumptions. -/
theorem observe_iff_matches (v w : Fin n → ℤ) :
    O.observe S v = O.observe S w ↔ O.Matches S (O.A *ᵥ w) v := by
  rw [← sub_eq_zero, ← map_sub, observe_zero_iff, matches_iff]

end Rows

namespace Data

variable (P : Data ℤ n p q k) (O : Rows ℤ J n) (S : Finset J)

/-- The module in (21.15) agrees with the actual hidden input directions. -/
theorem hidden_iff_ker (u : Fin n → ℤ) :
    P.Hidden O S u ↔ u ∈ P.N ⊓ LinearMap.ker (O.observe S).toIntLinearMap := by
  rw [Submodule.mem_inf, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap,
    O.observe_zero_iff]
  rfl

/-- Equality of actual observations characterizes hidden differences
on the affine input family. -/
theorem observe_iff_hidden {v w} (hv : v ∈ P.F) (hw : w ∈ P.F) :
    O.observe S v = O.observe S w ↔ P.Hidden O S (v - w) := by
  rw [O.observe_iff_matches]
  exact ⟨fun h => P.hidden_sub O S hv hw h (O.matches_self S w),
    fun h => (O.matches_iff S v w).mpr h.2⟩

end Data
end SHIGURE.Correction.Effective
