import Formal.SHIGURE.Part4.DeformationsObstructions.PatchFitting

/-! # Normalizing the row order of a full minor in Theorem 12.21(3)

## Implementation notes

A minor may list its rows in an arbitrary order. Reindex its columns
by the inverse permutation at the same time to preserve the determinant.
The remaining variables are precisely the complement of the image.
-/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra Extension
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V : Type v} {n : ℕ} (F : Fin n → MvPolynomial V B)

open Fitting

/-- A full minor uses all rows up to a permutation. A simultaneous
permutation of rows and columns puts it into the required order. -/
theorem reorder (r : Fin n ↪ Fin n) (c : Fin n ↪ V) :
    ∃ d : Fin n ↪ V, ((full F (coords F)).submatrix r c).det =
      ((full F (coords F)).submatrix id d).det := by
  let p := Equiv.ofBijective r (Finite.injective_iff_bijective.mp r.injective)
  refine ⟨p.symm.toEmbedding.trans c,?_⟩
  rw [← Matrix.det_submatrix_equiv_self p.symm,Matrix.submatrix_submatrix]
  have h : r ∘ p.symm = _root_.id := funext fun i => p.apply_symm_apply i
  rw [h]
  rfl

/-- The remaining variables are the complement of the selected columns. -/
abbrev Rest (c : Fin n ↪ V) := {j : V // j ∉ Set.range c}

/-- The variable order which exhibits this chart. -/
def split (c : Fin n ↪ V) : (Fin n ⊕ Rest c) ≃ V := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective c c.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range c))

/-- Each selected column is in the specified position. -/
theorem split_inl (c : Fin n ↪ V) (i : Fin n) : split c (.inl i) = c i := rfl

/-- The element inverted on this chart is exactly the selected determinant. -/
theorem delta_split (c : Fin n ↪ V) :
    delta F (split c) = ((full F (coords F)).submatrix id c).det := rfl

end SHIGURE.SmoothPatch
