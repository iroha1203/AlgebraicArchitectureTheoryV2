import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotBase

/-!
# The ambient ring in the coefficient sequence of (12.4)

The right unitor of the tensor product compares the two quotient maps
on generators before any flatness assumption is needed.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor.FlatChange
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  (J : Ideal R)

/-- Scalar extension of the middle term of the ideal sequence. -/
def ambientIso (R : Type u) [CommRing R] (S : Type u) [CommRing S] [Algebra R S] :
    (extend R S).obj (ModuleCat.of R R) ≅ ModuleCat.of S S :=
  letI := (algebraMap R S).toAlgebra
  (Algebra.TensorProduct.rid R S S).toLinearEquiv.toModuleIso

/-- Agreement with the specified map of ambient rings on a pure tensor. -/
theorem ambientIso_pure (s : S) (x : R) :
    (ambientIso R S).hom (pure S (X := ModuleCat.of R R) s x) = algebraMap R S x * s := by
  letI := (algebraMap R S).toAlgebra
  rfl

/-- The right square in the comparison of the coefficient sequences. -/
theorem quotient_square :
    (ambientIso R S).hom ≫ (idealSequence (imageIdeal S J)).g =
      (extend R S).map (idealSequence J).g ≫ (factorIso S J).hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change Ideal.Quotient.mk _ ((ambientIso R S).hom (pure S (X := ModuleCat.of R R) 1 x)) =
    (factorIso S J).hom (pure S (X := factor J) 1 (Ideal.Quotient.mk J x))
  rw [ambientIso_pure, factorIso_pure]

end SHIGURE.LawIntersection
