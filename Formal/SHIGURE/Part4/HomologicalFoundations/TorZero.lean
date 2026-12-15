import Formal.SHIGURE.Part4.HomologicalFoundations.TorModel
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Degree zero of the tensor complex in Appendix C.3

Implementation notes. In Proposition C.10 the connecting morphism takes a
cycle to a class represented in degree zero of the chosen resolution.
Using the augmentation on opcycles keeps this representative visible.
Passing through the default projective resolution would require a further
comparison of representatives. Right exactness follows from the tensor-Hom
adjunction and the symmetry of the tensor product.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex

universe u
variable {R : Type u} [CommRing R] {X M N : ModuleCat.{u} R}

/-- C.3 and Proposition C.10 identify degree zero with ordinary tensor
via the augmentation of any projective resolution of the first factor. -/
def zeroIso (P : ProjectiveResolution X) (M : ModuleCat.{u} R) :
    (model P M).homology 0 ≅ (tensorLeft X).obj M := by
  haveI : CategoryTheory.Limits.PreservesFiniteColimits (tensor M) :=
    CategoryTheory.Limits.preservesFiniteColimits_of_natIso
      (BraidedCategory.tensorLeftIsoTensorRight M)
  exact ChainComplex.isoHomologyι₀ (model P M) ≪≫ asIso (P.fromLeftDerivedZero' (tensor M))

/-- For the coefficient maps of C.10, the arrow on degree-zero homology
is ordinary left tensoring under the augmentation isomorphisms. -/
theorem zeroIso_natural (P : ProjectiveResolution X) (f : M ⟶ N) :
    homologyMap (modelMap P f) 0 ≫ (zeroIso P N).hom =
      (zeroIso P M).hom ≫ (tensorLeft X).map f := by
  change homologyMap (modelMap P f) 0 ≫ (model P N).homologyι 0 ≫
      P.fromLeftDerivedZero' (tensor N) =
    ((model P M).homologyι 0 ≫ P.fromLeftDerivedZero' (tensor M)) ≫ (tensorLeft X).map f
  rw [homologyι_naturality_assoc, Category.assoc]
  apply congrArg ((model P M).homologyι 0 ≫ ·)
  rw [← cancel_epi ((model P M).pOpcycles 0), p_opcyclesMap_assoc,
    P.pOpcycles_comp_fromLeftDerivedZero', P.pOpcycles_comp_fromLeftDerivedZero'_assoc]
  exact whisker_exchange (P.π.f 0) f

end SHIGURE.DerivedTensor
