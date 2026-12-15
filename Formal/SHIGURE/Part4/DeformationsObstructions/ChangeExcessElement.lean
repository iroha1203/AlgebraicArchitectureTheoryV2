import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeExcessBoundary

/-!
# Computing the extension on actual intersection elements (Theorem 12.9)

Injectivity of the boundary detects equality of Tor classes. Its value on
a class lifted from the intersection is the tensor of one with the chosen
element. Thus the comparison agrees with extension on representatives.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor DerivedTensor.FlatChange

open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] (I J : Ideal R)

/-- The boundary square evaluated at a single Tor class. -/
theorem firstMap_change (t : tor (factor I) (factor J) 1) :
    firstMap (imageIdeal S I) (imageIdeal S J)
        ((quotientTorIso S I J 1).hom
          (pure S (X := tor (factor I) (factor J) 1) 1 t)) =
      tensorChange S I J (pure S (X := (tensor (ModuleCat.of R J)).obj (factor I))
        1 (firstMap I J t)) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (boundaryMap_change S I J).symm)
    (pure S (X := tor (factor I) (factor J) 1) 1 t)

/-- Transport of the Tor class specified by an intersection element in (12.4). -/
theorem quotientTorIso_element (x : ↥(I ⊓ J)) :
    (quotientTorIso S I J 1).hom (pure S (X := tor (factor I) (factor J) 1) 1
      ((first I J).symm (Submodule.Quotient.mk x))) =
    (first (imageIdeal S I) (imageIdeal S J)).symm
      (Submodule.Quotient.mk (imageElement S I J x)) := by
  apply firstMap_injective
  rw [firstMap_change, first_symm_mk, first_symm_mk, tensorChange_element]

/-- On generators, the comparison of intersection quotients sends the
class of x to the class of its image under the given ambient ring map. -/
theorem excessIso_element (x : ↥(I ⊓ J)) :
    (excessIso S I J).hom (pure S (X := ModuleCat.of R (excess I J)) 1
      (Submodule.Quotient.mk x)) =
    (Submodule.Quotient.mk (imageElement S I J x) :
      excess (imageIdeal S I) (imageIdeal S J)) := by
  change first (imageIdeal S I) (imageIdeal S J)
    ((quotientTorIso S I J 1).hom (pure S (X := tor (factor I) (factor J) 1) 1
      ((first I J).symm (Submodule.Quotient.mk x)))) = _
  rw [quotientTorIso_element, LinearEquiv.apply_symm_apply]

/-- The concrete formula on all pure tensors, including the new scalar. -/
theorem excessIso_pure (s : S) (x : ↥(I ⊓ J)) :
    (excessIso S I J).hom (pure S (X := ModuleCat.of R (excess I J)) s
      (Submodule.Quotient.mk x)) =
    s • (Submodule.Quotient.mk (imageElement S I J x) :
      excess (imageIdeal S I) (imageIdeal S J)) := by
  let X := ModuleCat.of R (excess I J)
  have h (z : X) : pure S (X := X) s z = s • pure S (X := X) 1 z := by
    letI := (algebraMap R S).toAlgebra
    change s ⊗ₜ[R] z = s • ((1 : S) ⊗ₜ[R] z)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul, excessIso_element]

end SHIGURE.LawIntersection
