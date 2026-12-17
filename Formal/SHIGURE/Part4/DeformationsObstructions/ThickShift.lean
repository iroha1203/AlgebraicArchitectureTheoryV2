import Formal.SHIGURE.Part4.Ariadne.ClassifyNativeZero
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! # Sign-preserving reindexing for affine deformations

## Implementation notes

The deformation grading uses the same differential as the relative
cell complex. Extend along the embedding starting at minus one to
avoid the sign attached to an odd shift of cochain complexes.
-/

noncomputable section
namespace SHIGURE.AffineReduction
universe u v w t
open CategoryTheory
variable (C : CochainComplex Ab.{u} ℕ)

/-- The degree convention of Section 12.4 embeds degree zero at minus one.
Extension along an embedding leaves every differential unchanged. -/
def lowerDegrees : CochainComplex Ab.{u} ℤ :=
  C.extend (ComplexShape.embeddingUpIntGE (-1))

/-- The source term in degree n occurs in degree n minus one. -/
def term (n : ℕ) : (lowerDegrees C).X ((n : ℤ) - 1) ≅ C.X n :=
  C.extendXIso (ComplexShape.embeddingUpIntGE (-1)) (by simp; omega)

/-- Both component identifications transport the differential with positive sign. -/
theorem differential (i j : ℕ) :
    (lowerDegrees C).d ((i : ℤ) - 1) ((j : ℤ) - 1) =
      (term C i).hom ≫ C.d i j ≫ (term C j).inv :=
  C.extend_d_eq (ComplexShape.embeddingUpIntGE (-1)) (by simp; omega) (by simp; omega)

/-- Reading a shifted differential in the original coordinates introduces no minus sign. -/
theorem read_d (i j : ℕ) (x : C.X i) :
    (term C j).hom ((lowerDegrees C).d ((i : ℤ) - 1) ((j : ℤ) - 1) ((term C i).inv x)) =
      C.d i j x := by
  rw [differential]
  simp

/-- Cohomology is identified at every such degree, including minus one. -/
def shiftedH (n : ℕ) (j : ℤ) (e : (n : ℤ) - 1 = j) :
    (lowerDegrees C).homology j ≃+ C.homology n :=
  (C.extendHomologyIso (ComplexShape.embeddingUpIntGE (-1)) (by simp; omega)).addCommGroupIsoToAddEquiv

end SHIGURE.AffineReduction
