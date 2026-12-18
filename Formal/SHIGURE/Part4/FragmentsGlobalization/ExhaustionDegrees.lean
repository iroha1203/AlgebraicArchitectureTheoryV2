import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # From nonnegative cochains to the conventions of Appendix C.4

## Implementation notes

Use extension by zero along the standard embedding of degrees.
This gives the comparison in Appendix C.4 without shifting the
original degrees or requiring any periodicity of the complex.
-/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory
variable {C D : CochainComplex Ab.{u} ℕ}

/-- Keep the actual elements and give them their canonical integer action. -/
def integers : Ab.{u} ⥤ ModuleCat.{u} ℤ where
  obj A := ModuleCat.of ℤ A
  map f := ModuleCat.ofHom f.hom.toIntLinearMap

/-- Additivity gives preservation of the two zero composites. -/
instance integersAdditive : integers.{u}.Additive where
  map_add := by intros; rfl

/-- Extend by zero in negative degrees after the change of coefficients. -/
def regrade : CochainComplex Ab.{u} ℕ ⥤ CochainComplex (ModuleCat.{u} ℤ) ℤ :=
  integers.mapHomologicalComplex _ ⋙
    (ComplexShape.embeddingUpIntGE 0).extendFunctor _

/-- The actual coordinates are unchanged in nonnegative degrees. -/
def nonnegative (C : CochainComplex Ab.{u} ℕ) {a : ℕ} {b : ℤ}
    (h : (ComplexShape.embeddingUpIntGE 0).f a = b) :
    ((regrade.obj C).X b) ≅ ModuleCat.of ℤ (C.X a) :=
  ((integers.mapHomologicalComplex _).obj C).extendXIso _ h

/-- Naturality of the coordinate identification for every map of complexes. -/
theorem nonnegative_natural (f : C ⟶ D) {a : ℕ} {b : ℤ}
    (h : (ComplexShape.embeddingUpIntGE 0).f a = b) :
    (regrade.map f).f b ≫ (nonnegative D h).hom =
      (nonnegative C h).hom ≫ integers.map (f.f a) := by
  change (HomologicalComplex.extendMap _ _).f b ≫ _ = _
  unfold nonnegative
  rw [HomologicalComplex.extendMap_f _ _ h, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

/-- A missing degree has a single possible cochain. -/
theorem absent (C : CochainComplex Ab.{u} ℕ) (b : ℤ)
    (h : ∀ a, (ComplexShape.embeddingUpIntGE 0).f a ≠ b) :
    Subsingleton ((regrade.obj C).X b) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (((integers.mapHomologicalComplex _).obj C).isZero_extend_X _ b h)

end SHIGURE.Exhaustion
