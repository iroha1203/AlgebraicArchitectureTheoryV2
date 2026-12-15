import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedExact
import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveComplex

/-!
# The differential of the good truncation in degrees one and zero (C.1)

Degree zero is unchanged by normalization. In degree one the differential
descends to the quotient by the image from degree two. The two comparison
isomorphisms intertwine this map with the differential of (C.1).
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory PolynomialResolution
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The degree-zero comparison is the normalization inclusion itself. -/
def zeroEquiv : (full A).X 0 ≃ₗ[A] (presentation A 0).CotangentSpace :=
  LinearEquiv.ofBijective (incl (forms A) 0).hom
    ⟨incl_injective (forms A) 0, incl_zero_surjective (forms A)⟩

/-- Differential of the good truncation, induced on the degree-one quotient. -/
def quotientD : firstQuotient A →ₗ[A] (full A).X 0 :=
  (LinearMap.range ((full A).d 2 1).hom).liftQ ((full A).d 1 0).hom (by
    rintro _ ⟨z, rfl⟩
    exact ConcreteCategory.congr_hom ((full A).d_comp_d 2 1 0) z)

/-- On the two remaining terms, the comparison identifies the quotient
differential with the actual relation-to-differential map of (C.1). -/
theorem quotientD_compare (w : firstQuotient A) :
    zeroEquiv A (quotientD A w) =
      (Conormal.complex (presentation A 0)).d 1 0 (quotientEquiv A w) := by
  rw [Conormal.complex_d]
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  exact (toRelation_d A v).symm

end SHIGURE.Cotangent
