import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Field.Defs

/-! # Finite basis arithmetic for steps 3 and 5 of Theorem 11.7

## Implementation notes

Use full arrays for the computations. The finitely supported functions
in the mathematical presentations are read pointwise. The algorithms
take arrays of basis vectors and linear forms, with no choice of a
basis or decidability assumption on the vector space.
-/

namespace SHIGURE.Ariadne.Represent
open Module
universe o u v w
variable {k : Type o} [Field k] {X : Type u} [AddCommMonoid X] [Module k X]
  {I : Type v} {J : Type w} [Fintype I]

/-- Step 5. Expand a full coefficient array as a finite sum. -/
def synth (cols : I → X) (z : I → k) : X := ∑ i, z i • cols i

/-- Step 5. Read the full array in the supplied coordinate rows. -/
def analyze (rows : J → X →ₗ[k] k) (v : X) : J → k := fun j => rows j v

/-- Theorem 11.7, step 5. Change coordinates using the old columns
and the new rows, including an empty source index for a zero space. -/
def transform (cols : I → X) (rows : J → X →ₗ[k] k) (z : I → k) : J → k :=
  analyze rows (synth cols z)

/-- Step 5. On an effective basis, expansion and reading give the
exact inverse maps for arbitrary arrays, for use in enumeration. -/
theorem inverse (b : Basis I k X) : Function.LeftInverse (analyze b.coord) (synth b) ∧
    Function.RightInverse (analyze b.coord) (synth b) := by
  constructor
  · intro z
    change b.equivFun (∑ i, z i • b i) = z
    rw [← b.equivFun_symm_apply, b.equivFun.apply_symm_apply]
  · intro x
    exact b.sum_repr x

/-- Step 3. On the coefficients used by the comparison functors, the
algorithm expands exactly the vector represented by the old basis. -/
theorem synth_repr (b : Basis I k X) (z : I →₀ k) : synth b z = b.repr.symm z := by
  have h := b.sum_repr (b.repr.symm z)
  rw [b.repr.apply_symm_apply] at h
  exact h

/-- Step 5. Each output entry is the coefficient of the same vector
in the new basis, with no ordering requirement on the two bases. -/
theorem transform_apply (b : Basis I k X) (c : Basis J k X) (z : I →₀ k) (j : J) :
    transform b c.coord z j = c.repr (b.repr.symm z) j := by
  rw [transform, synth_repr]
  rfl

end SHIGURE.Ariadne.Represent
