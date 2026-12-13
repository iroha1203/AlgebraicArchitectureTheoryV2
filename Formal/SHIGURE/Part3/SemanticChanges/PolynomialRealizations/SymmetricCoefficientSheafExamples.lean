import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientPullback
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! # A genuine nonlinear coefficient on the structure sheaf

The degree-two coefficient evaluates to squaring on every scheme. On the
actual affine scheme Spec ℤ, this evaluation is not additive in its input
point, distinguishing polynomial realization from structure-linear maps.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent MinimalScheme

/-- On the actual affine scheme Spec ℤ, coefficient evaluation need not be additive in the input. -/
theorem specInt_square_coefficient_not_additive :
    let X := Scheme.Spec.obj (op (CommRingCat.of ℤ))
    let E := unitModule X
    coefficientEvaluationMap E E 2 (𝟙 E + 𝟙 E) ≠
      coefficientEvaluationMap E E 2 (𝟙 E) + coefficientEvaluationMap E E 2 (𝟙 E) := by
  dsimp only
  let X := Scheme.Spec.obj (op (CommRingCat.of ℤ))
  let E := unitModule X
  let U : X.Opensᵒᵖ := op ⊤
  let c := symmetricCoefficientPure E E 2 ⟨2, by decide⟩ U
    (1 : X.presheaf.obj U) (fun _ => unitCoordinateFunctional U)
  intro h
  have q := congrArg (fun f => f.val.app U c) h
  change (coefficientEvaluationMap E E 2 (𝟙 E + 𝟙 E)).val.app U c =
    (coefficientEvaluationMap E E 2 (𝟙 E)).val.app U c +
      (coefficientEvaluationMap E E 2 (𝟙 E)).val.app U c at q
  dsimp only [c] at q
  rw [coefficientEvaluationMap_square, coefficientEvaluationMap_square] at q
  change ((1 : X.presheaf.obj U) + 1) ^ 2 = 1 ^ 2 + 1 ^ 2 at q
  have bad := congrArg ((Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom.hom) q
  simp only [map_pow, map_add, map_one] at bad
  norm_num at bad

/-- The structure sheaf is free of rank one on affines, supplying both local freeness hypotheses for
reduction modulo two in Proposition 7.9(4). -/
private theorem structureLine_finiteLocallyFree (X : Scheme) :
    IsFiniteLocallyFreeModule (unitModule X) := by
  apply isFiniteLocallyFreeModule_iff_on_affineOpens.mpr
  intro U
  refine ⟨ModuleCat.of Γ(X, U.1) Γ(X, U.1),
    CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
      ⟨inferInstance, inferInstance⟩, ⟨?_⟩⟩
  exact tildeSelf ≪≫ (RealizationFamilies.unitModulePullbackIso U.property.fromSpec).symm ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app (unitModule X)).symm

/-- The actual coefficient comparison on reduction of integers modulo two.
No flatness or inversion of two is imposed on this real scheme morphism. -/
def modTwoStructureLineCoefficientPullbackIso (d : ℕ) :
    let X := Spec (CommRingCat.of ℤ)
    let Y := Spec (CommRingCat.of (ZMod 2))
    let f : Y ⟶ X := Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))
    (Scheme.Modules.pullback f).obj
        (symmetricCoefficientSheaf (unitModule X) (unitModule X) d) ≅
      symmetricCoefficientSheaf ((Scheme.Modules.pullback f).obj (unitModule X))
        ((Scheme.Modules.pullback f).obj (unitModule X)) d := by
  dsimp only
  exact symmetricCoefficientPullbackIso _ _ _ (structureLine_finiteLocallyFree _)
    (structureLine_finiteLocallyFree _) d

end SHIGURE.PolynomialRealizations
