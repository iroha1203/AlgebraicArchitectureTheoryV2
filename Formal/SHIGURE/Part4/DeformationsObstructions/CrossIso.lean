import Formal.SHIGURE.Part4.DeformationsObstructions.CrossRange
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossDelta

/-!
# The first Tor of two quotient rings (Theorem 12.9)

Implementation notes. The boundary identifies Tor₁ with the range of
the pure-tensor map. Quotienting that map by its kernel gives the third
isomorphism of (12.4), together with its value on representatives.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (I J : Ideal R)

/-- The Tor connecting map in the coefficient sequence of J. -/
def firstMap : tor (factor I) (factor J) 1 →ₗ[R] (R ⧸ I) ⊗[R] J :=
  (connecting (factor I) (idealSequence_exact J)).hom

/-- The middle coefficient R is free, so the boundary embeds Tor₁. -/
theorem firstMap_injective : Function.Injective (firstMap I J) := by
  haveI : Module.Flat R (idealSequence J).X₂ := inferInstanceAs (Module.Flat R R)
  exact connecting_injective (factor I) (idealSequence_exact J)

/-- The two maps to the ordinary tensor product have the same range. -/
theorem firstMap_range :
    LinearMap.range (firstMap I J) = LinearMap.range (toTensor I J) := by
  rw [toTensor_range]
  ext x
  exact (exact_connecting (factor I) (idealSequence_exact J) x).symm

/-- The third isomorphism of (12.4), via the two descriptions of the kernel. -/
def first : tor (factor I) (factor J) 1 ≃ₗ[R] excess I J :=
  LinearEquiv.ofInjective _ (firstMap_injective I J) ≪≫ₗ
    LinearEquiv.ofEq _ _ (firstMap_range I J) ≪≫ₗ
    (toTensor I J).quotKerEquivRange.symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (toTensor_ker I J)

/-- The class of a common element corresponds to the pure tensor 1 ⊗ x. -/
theorem first_symm_mk (x : ↥(I ⊓ J)) :
    firstMap I J ((first I J).symm (Submodule.Quotient.mk x)) = toTensor I J x := by
  let e := LinearEquiv.ofInjective _ (firstMap_injective I J)
  let a := LinearEquiv.ofEq _ _ (firstMap_range I J)
  change (e (e.symm (a.symm ((toTensor I J).quotKerEquivRange
    (Submodule.Quotient.mk x))))).val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end SHIGURE.LawIntersection
