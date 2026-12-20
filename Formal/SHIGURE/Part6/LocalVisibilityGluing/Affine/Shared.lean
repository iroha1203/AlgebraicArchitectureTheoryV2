import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Product

/-! # The matrix of actual and published differences

Proposition 20.26, comparison of the matrix tests with (20.7).

## Implementation notes

We generate each column by applying the endpoint restrictions to a
coordinate vector in the product space. The shared difference takes
place in the original shared space, before applying a selected public
matrix. Both tests are proved equivalent to the corresponding membership
conditions of Construction 20.21.
-/

namespace SHIGURE.LocalVisibility.Affine.Data

open Matrix Smith
universe r i d
variable {R : Type r} [CommRing R]
variable {I : Type i} [Fintype I] [LinearOrder I]
variable {E : Type d} [Fintype E] [LinearOrder E] (D : Data R I E)

/-- The difference of the two endpoint restrictions at an overlap. -/
def difference (x : Fin (size D.n) → R) (d : E) : Fin (D.w d) → R :=
  D.first d *ᵥ unpack D.n x (D.left d) - D.second d *ᵥ unpack D.n x (D.right d)

/-- Construct the shared difference matrix `H` from the specified restrictions. -/
def differenceMatrix : Mat R (size D.w) (size D.n) :=
  columnsOf fun x => pack D.w (D.difference x)

/-- The generated matrix computes all differences on arbitrary coordinates. -/
theorem differenceMatrix_mulVec (x : Fin (size D.n) → R) :
    D.differenceMatrix *ᵥ x = pack D.w (D.difference x) := by
  let f : (Fin (size D.n) → R) →ₗ[R] (Fin (size D.w) → R) :=
    { toFun := fun z => pack D.w (D.difference z)
      map_add' := fun z y => by
        apply congrArg (pack D.w) (a₂ := D.difference z + D.difference y)
        funext d
        change D.first d *ᵥ (unpack D.n z (D.left d) + unpack D.n y (D.left d)) -
          D.second d *ᵥ (unpack D.n z (D.right d) + unpack D.n y (D.right d)) =
            D.difference z d + D.difference y d
        rw [Matrix.mulVec_add, Matrix.mulVec_add, add_sub_add_comm]
        rfl
      map_smul' := fun c z => by
        apply congrArg (pack D.w) (a₂ := c • D.difference z)
        funext d
        change D.first d *ᵥ (c • unpack D.n z (D.left d)) -
          D.second d *ᵥ (c • unpack D.n z (D.right d)) = c • D.difference z d
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub]
        rfl }
  exact columnsOf_mulVec f x

/-- Recover the differences at a tuple of local solutions, without any
parameter choices. -/
theorem differenceMatrix_packFamily (x : ∀ i, D.F i) :
    D.differenceMatrix *ᵥ D.packFamily x =
      pack D.w (fun d => D.first d *ᵥ (x (D.left d)).val.val -
        D.second d *ᵥ (x (D.right d)).val.val) := by
  rw [differenceMatrix_mulVec]
  unfold difference packFamily
  rw [unpack_pack]

/-- The first matrix equality is exactly actual matching in (20.7). -/
theorem actual_iff_zero (x : ∀ i, D.F i) :
    x ∈ D.shared.actual D.F ↔ D.differenceMatrix *ᵥ D.packFamily x = 0 := by
  rw [mem_actual, differenceMatrix_packFamily, pack_zero_iff]
  exact forall_congr' fun _ => sub_eq_zero.symm

variable {q : E → ℕ} (Q : ∀ d, Mat R (q d) (D.w d))

/-- The second matrix equality is exactly public matching in (20.7). -/
theorem published_iff_zero (x : ∀ i, D.F i) :
    x ∈ D.shared.published D.F (D.u Q) ↔
      blocks D.w Q *ᵥ (D.differenceMatrix *ᵥ D.packFamily x) = 0 := by
  rw [mem_published, differenceMatrix_packFamily, blocks_pack, pack_zero_iff]
  apply forall_congr'
  intro d
  rw [Matrix.mulVec_sub, sub_eq_zero]

end SHIGURE.LocalVisibility.Affine.Data
