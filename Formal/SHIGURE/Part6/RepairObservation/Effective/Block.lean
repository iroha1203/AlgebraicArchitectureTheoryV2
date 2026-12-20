import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Stacked

/-! # Systems with two blocks of unknowns

Proposition 21.9 and Theorem 21.25, joint systems.

## Implementation notes

Use the ordered sum of two finite ordinals to retain each block of
unknowns separately. Both systems below have the same form A x − B y.
The column construction of Proposition 20.26 converts this operation
directly to a finite matrix, including empty row and column blocks.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith LocalVisibility.Affine
universe r
variable {R : Type r} [CommRing R] {a b c : ℕ}

/-- The matrix with adjacent column blocks A and −B. -/
def difference (A : Mat R a b) (B : Mat R a c) : Mat R a (b + c) :=
  columnsOf fun x => A *ᵥ headRows x - B *ᵥ tailRows x

/-- Multiplication amounts to applying the two operators to their own blocks. -/
theorem difference_mulVec (A : Mat R a b) (B : Mat R a c) (x : Fin (b + c) → R) :
    difference A B *ᵥ x = A *ᵥ headRows x - B *ᵥ tailRows x := by
  let H : (Fin (b + c) → R) →ₗ[R] (Fin b → R) :=
    { toFun := headRows
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : (Fin (b + c) → R) →ₗ[R] (Fin c → R) :=
    { toFun := tailRows
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact columnsOf_mulVec (A.mulVecLin.comp H - B.mulVecLin.comp T) x

/-- Arbitrary choices for the two blocks produce the intended equation. -/
theorem difference_append (A : Mat R a b) (B : Mat R a c) (x : Fin b → R) (y : Fin c → R) :
    difference A B *ᵥ Fin.append x y = A *ᵥ x - B *ᵥ y := by
  rw [difference_mulVec, headRows_append, tailRows_append]

/-- In particular, dropping the second block is itself a matrix operation. -/
theorem difference_zero_mulVec (A : Mat R a b) (x : Fin (b + c) → R) :
    difference A (0 : Mat R a c) *ᵥ x = A *ᵥ headRows x := by
  rw [difference_mulVec, Matrix.zero_mulVec, sub_zero]

end SHIGURE.Correction.Effective
