import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Equivalence

/-! # Restricting a comparison functor on a common family of objects

For Proposition 7.9 the two descriptions of a change use the same object
and different arrows. Pull back both categories to any family of admissible
objects without selecting or identifying any of their comparisons.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations

open CategoryTheory

variable {C D X : Type*} [Category C] [Category D] (F : C ⥤ D) (r : X → C)

/-- Apply the given comparison functor to every arrow between the indicated objects. -/
def restrictComparisons : InducedCategory C r ⥤ InducedCategory D (F.obj ∘ r) where
  obj x := x
  map f := InducedCategory.homMk (F.map f.hom)
  map_id _ := InducedCategory.hom_ext (F.map_id _)
  map_comp _ _ := InducedCategory.hom_ext (F.map_comp _ _)

/-- The same preimage of an arbitrary comparison works after imposing the object condition. -/
def restrictComparisonsFullyFaithful (h : F.FullyFaithful) :
    (restrictComparisons F r).FullyFaithful where
  preimage f := InducedCategory.homMk (h.preimage f.hom)
  map_preimage f := InducedCategory.hom_ext (h.map_preimage f.hom)
  preimage_map f := InducedCategory.hom_ext (h.preimage_map f.hom)

/-- An equivalence on the specified family, retaining every arrow of the two presentations. -/
def restrictComparisonEquivalence (h : F.FullyFaithful) :
    InducedCategory C r ≌ InducedCategory D (F.obj ∘ r) := by
  letI : (restrictComparisons F r).IsEquivalence :=
    { faithful := (restrictComparisonsFullyFaithful F r h).faithful
      full := (restrictComparisonsFullyFaithful F r h).full
      essSurj := ⟨fun x => ⟨x, ⟨Iso.refl _⟩⟩⟩ }
  exact (restrictComparisons F r).asEquivalence

end SHIGURE.PolynomialRealizations
