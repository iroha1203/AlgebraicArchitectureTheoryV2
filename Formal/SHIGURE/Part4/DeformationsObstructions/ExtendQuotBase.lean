import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorProduct
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossTensor

/-!
# Extending the classical quotients of (12.4)

Use the algebra isomorphism induced by the map of ambient rings. Its
underlying module map is the one used in the tensor and Tor comparisons.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor.FlatChange
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  (I J : Ideal R)

/-- The residual ideal after changing the ambient ring. -/
abbrev imageIdeal := I.map (algebraMap R S)

/-- Scalar extension of the quotient identifies it with the quotient by the image ideal. -/
def factorIso : (extend R S).obj (factor I) ≅ factor (imageIdeal S I) :=
  letI := (algebraMap R S).toAlgebra
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm.toLinearEquiv.toModuleIso

/-- Formula on representatives for the scalar extension of a factor. -/
theorem factorIso_pure (s : S) (x : R) :
    (factorIso S I).hom (pure S (X := factor I) s (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk (imageIdeal S I) (algebraMap R S x * s) := by
  letI := (algebraMap R S).toAlgebra
  exact Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul S I s x

/-- The quotient comparison expressed with the sum of the two image ideals. -/
def sumIso : (extend R S).obj (factor (I ⊔ J)) ≅ factor (imageIdeal S I ⊔ imageIdeal S J) :=
  factorIso S (I ⊔ J) ≪≫ eqToIso (congrArg factor (Ideal.map_sup _ _ _))

/-- Formula on representatives for the classical intersection. -/
theorem sumIso_pure (s : S) (x : R) :
    (sumIso S I J).hom (pure S (X := factor (I ⊔ J)) s (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk (imageIdeal S I ⊔ imageIdeal S J) (algebraMap R S x * s) := by
  have h (K : Ideal S) (e : imageIdeal S (I ⊔ J) = K) :
      (factorIso S (I ⊔ J) ≪≫ eqToIso (congrArg factor e)).hom
          (pure S (X := factor (I ⊔ J)) s (Ideal.Quotient.mk _ x)) =
        Ideal.Quotient.mk K (algebraMap R S x * s) := by
    subst K
    exact factorIso_pure S (I ⊔ J) s x
  exact h _ (Ideal.map_sup _ _ _)

end SHIGURE.LawIntersection
