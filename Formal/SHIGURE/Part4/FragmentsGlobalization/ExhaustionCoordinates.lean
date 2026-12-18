import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionDegrees
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionTransfer

/-! # Coordinate implementation of regrading in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory
variable {C D : CochainComplex Ab.{u} ℕ}

/-- Read a cochain in an original degree without the extension. -/
def coordinates (C : CochainComplex Ab.{u} ℕ) {a : ℕ} {b : ℤ}
    (h : (ComplexShape.embeddingUpIntGE 0).f a = b) :
    (regrade.obj C).X b ≃ C.X a :=
  (nonnegative C h).toLinearEquiv.toEquiv

/-- Projecting and changing coordinates commute at every nonnegative degree. -/
theorem coordinates_apply (f : C ⟶ D) {a : ℕ} {b : ℤ}
    (h : (ComplexShape.embeddingUpIntGE 0).f a = b) (x : (regrade.obj C).X b) :
    coordinates D h ((regrade.map f).f b x) = f.f a (coordinates C h x) :=
  ConcreteCategory.congr_hom (nonnegative_natural f h) x

/-- Regrading preserves surjectivity in every degree, including negative ones. -/
theorem regrade_onto (f : C ⟶ D) (s : ∀ i, Function.Surjective (f.f i)) (b : ℤ) :
    Function.Surjective ((regrade.map f).f b) := by
  by_cases h : ∃ a, (ComplexShape.embeddingUpIntGE 0).f a = b
  · obtain ⟨a,e⟩ := h
    exact transfer_onto (coordinates C e) (coordinates D e) (coordinates_apply f e) (s a)
  · haveI := absent D b (not_exists.mp h)
    exact fun _ => ⟨0,Subsingleton.elim _ _⟩

end SHIGURE.Exhaustion
