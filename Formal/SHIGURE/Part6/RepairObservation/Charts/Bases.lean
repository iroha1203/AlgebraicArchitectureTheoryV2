import Formal.SHIGURE.Part6.RepairObservation.Charts.Coordinates

/-! # Kernel and image bases in Proposition 21.13

## Implementation notes

The regular formulas give linear equivalences to tuples free on the
nonpivot columns and on the pivot columns, respectively. Passing these
two equivalences to the basis constructor preserves their explicit
inverse maps, including in the zero rank case.
-/

noncomputable section

namespace SHIGURE.RepairCharts.Pivot

open Matrix Module

variable {R : Type*} [CommRing R] {I : Type*} {N : Type*} {r : ℕ}
  (p : Pivot I N r) (A : Matrix I N R) [Fintype N] [DecidableEq N] (h : p.Valid A)

/-- Kernel coordinates are exactly the values on the unselected columns.
Their inverse uses the regular lift from the pivot chart. -/
def kernelCoordinates : LinearMap.ker A.mulVecLin ≃ₗ[R] (p.Free → R) where
  toFun x j := x.val j.val
  invFun v := ⟨p.liftFree A v, p.liftFree_kernel A h v⟩
  left_inv x := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply p.kernel_zero A h
    · have hx : A *ᵥ x.val = 0 := x.property
      rw [mulVec_sub, liftFree_kernel _ _ h, hx, sub_self]
    · intro j
      exact sub_eq_zero.mpr (p.liftFree_apply A (fun k => x.val k.val) j)
  right_inv v := funext (p.liftFree_apply A v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The regular basis of the kernel indexed by the free variables. -/
def kernelBasis : Basis p.Free R (LinearMap.ker A.mulVecLin) :=
  Basis.ofEquivFun (p.kernelCoordinates A h)

/-- The kernel basis vector at a free column is obtained by placing
one there and subtracting the pivot solution for its image. -/
theorem kernelBasis_apply (j : p.Free) :
    (p.kernelBasis A h j).val = p.liftFree A (Pi.single j 1) := by
  rw [kernelBasis, Basis.coe_ofEquivFun]
  rfl

/-- The image is free on the selected columns, with coordinates obtained
by applying the inverse pivot to the selected rows of an image element. -/
def imageCoordinates : LinearMap.range A.mulVecLin ≃ₗ[R] (Fin r → R) where
  toFun x := (p.block A)⁻¹ *ᵥ (x.val ∘ p.row)
  invFun v := ⟨A.submatrix id p.col *ᵥ v, p.insertCols R *ᵥ v, by
    rw [mulVecLin_apply, mulVec_mulVec, p.mul_insertCols]⟩
  left_inv x := by
    apply Subtype.ext
    change A.submatrix id p.col *ᵥ ((p.block A)⁻¹ *ᵥ (x.val ∘ p.row)) = x.val
    rw [mulVec_mulVec, ← p.mul_solve]
    exact (p.solve_iff A h _).mpr x.property
  right_inv v := by
    change (p.block A)⁻¹ *ᵥ (p.block A *ᵥ v) = v
    rw [mulVec_mulVec, (p.block A).nonsing_inv_mul h.unit, one_mulVec]
  map_add' x y := mulVec_add _ (x.val ∘ p.row) (y.val ∘ p.row)
  map_smul' a x := mulVec_smul _ a (x.val ∘ p.row)

/-- The regular basis of the image indexed by the pivot columns. -/
def imageBasis : Basis (Fin r) R (LinearMap.range A.mulVecLin) :=
  Basis.ofEquivFun (p.imageCoordinates A h)

/-- The image basis consists of exactly the original selected columns. -/
theorem imageBasis_apply (j : Fin r) :
    (p.imageBasis A h j).val = A.col (p.col j) := by
  rw [imageBasis, Basis.coe_ofEquivFun]
  exact mulVec_single_one (A.submatrix id p.col) j

end SHIGURE.RepairCharts.Pivot
