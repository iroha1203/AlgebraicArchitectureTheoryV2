import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialSingleCoefficientPoint

/-! # The affine tests of Construction 8.8 over the ground scheme

## Implementation notes

The polynomial diagrams live over Spec k. Postcomposing the structure maps
of all R-algebras with the given p puts their tests in that slice. Keeping
the original affine arrows lets the fixed point and the diagrams use the
same coefficient transport without choosing new algebra structures.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory AlgebraicGeometry
open NativeDecoratedTransport.PolynomialCoefficientPoints

variable {k R : Type u} [CommRing k] [CommRing R] (p : Spec (.of R) ⟶ Spec (.of k))

/-- Construction 8.8. Restrict diagrams over the polynomial ground scheme
along the given coefficient point p and every R-algebra structure map. -/
def algebraGroundTests : CommAlgCat.{u} R ⥤ (Over (Spec (.of k)))ᵒᵖ where
  obj S := Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ p))
  map {S T} f := by
    refine Quiver.Hom.op (Over.homMk ((algebraSpecTests R).map f).unop ?_)
    change ((algebraSpecTests R).map f).unop ≫
      (Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ p) =
        Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ p
    rw [← Category.assoc]
    have h := congrArg Quiver.Hom.unop (algebraSpecTests_triangle f)
    exact congrArg (fun g => g ≫ p) h
  map_id S := by
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    exact congrArg Quiver.Hom.unop ((algebraSpecTests R).map_id S)
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    exact congrArg Quiver.Hom.unop ((algebraSpecTests R).map_comp f g)

/-- Construction 8.8 API for `algebraGroundTests`. Forgetting the map to
Spec k recovers the coefficient arrow used to transport the fixed point
along the given R-algebra homomorphism. -/
theorem algebraGroundTests_map_unop_left {S T : CommAlgCat.{u} R} (f : S ⟶ T) :
    ((algebraGroundTests p).map f).unop.left = ((algebraSpecTests R).map f).unop := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
