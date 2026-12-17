import Formal.SHIGURE.Part4.Ariadne.AffineBasisTable
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Finite inversion and the reference lift in Theorem 11.13

## Implementation notes

For a permutation each output occurs in a unique row. Summing the
matching row indices uses only the forward values and the finite
domain. Reading the inverse component of an affine equivalence
would require information absent from the primitive table.
-/

namespace SHIGURE.Ariadne.AffineTower
universe u v w t
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable [Fintype A] [DecidableEq A]

/-- Scan the finite table of Theorem 11.13 for all preimages of an output.
The sum is defined even on tables with repeated values. -/
def inverseTable (f : A → A) (y : A) : A :=
  ∑ x : A, if f x = y then x else 0

/-- Theorem 11.13. Invertibility of each primitive operation ensures that
the scan returns exactly its inverse at every entry. -/
theorem inverseTable_table (g : A ≃ᵃ[k] A) :
    inverseTable (table g) = table g⁻¹ := by
  funext y
  change (∑ x : A, if g x = y then x else 0) = g.symm y
  rw [Finset.sum_eq_single_of_mem (g.symm y) (Finset.mem_univ _)]
  · exact if_pos (g.apply_symm_apply y)
  · intro x _ hx
    apply if_neg
    intro h
    exact hx (g.injective (h.trans (g.apply_symm_apply y).symm))

variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))

/-- Theorem 11.13. The original and reference tables reconstruct the
actual upper lift even when the two linear parts differ. -/
theorem table_lift (a : Edge V) :
    table (k := k) (A := A) (arrow ((selection L R).lift a)) =
      table (R a) ∘ inverseTable (table (L a)) := by
  refine (congrArg (table (k := k) (A := A)) (lift L R a)).trans ?_
  rw [inverseTable_table, table_mul]

end SHIGURE.Ariadne.AffineTower
