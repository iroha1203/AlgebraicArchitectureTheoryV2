import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-! # The wrong parameter mark fails the concrete D(6) square -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open ActualModelExamples SheafPolynomialQuadraticExamples

private abbrev P := Scheme.Modules.pullback overlapToTwo
private abbrev R := Scheme.Modules.pullback overlapToThree
private abbrev E := P.obj ((localData.obj (0 : Fin 2)).str.carrier SortName.parameter)
private abbrev F := R.obj ((localData.obj (1 : Fin 2)).str.carrier SortName.parameter)
private abbrev L := P.obj ((Scheme.Modules.pullback (localMap 0)).obj line)
private abbrev M := R.obj ((Scheme.Modules.pullback (localMap 1)).obj line)

private def fixedTransition : L ⟶ M :=
  RealizationFamilies.canonicalModuleTransition localCover line line_finiteLocallyFree.quasiCoherent
    overlapMap (i := (0 : Fin 2)) (j := (1 : Fin 2))
    overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle

private def fixedTransitionIso : L ≅ M :=
  RealizationFamilies.moduleCompositionIso (localMap 0) overlapToTwo overlapMap overlapToTwo_triangle line ≪≫
    (RealizationFamilies.moduleCompositionIso (localMap 1) overlapToThree overlapMap overlapToThree_triangle line).symm

private theorem fixedTransition_hom : fixedTransition = fixedTransitionIso.hom :=
  RealizationFamilies.canonicalModuleTransition_eq_composition localCover line line_finiteLocallyFree.quasiCoherent
    overlapMap (i := (0 : Fin 2)) (j := (1 : Fin 2))
    overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle

private def originalTransition : E ⟶ F :=
  ((polynomialCarrierDescentData (equationTheory actualEquations) (fun _ => 1) quadraticBounds
    localCover localData SortName.parameter).hom overlapMap (i₁ := (0 : Fin 2)) (i₂ := (1 : Fin 2))
    overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle).hom

/-- The original parameter triangle at the two specified D(6) legs. -/
def ParameterOverlapSquare (left : E ⟶ L) (right : F ⟶ M) : Prop :=
  left ≫ fixedTransition = originalTransition ≫ right

private theorem badParameterTwo :
    (badParameterMark 0).hom = (parameterMark 0).hom := by
  rw [badParameterMark, if_pos rfl]

private theorem badParameterThree :
    (badParameterMark 1).hom = -(parameterMark 1).hom := by
  rw [badParameterMark, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  change (-𝟙 _) ≫ (parameterMark 1).hom = -(parameterMark 1).hom
  exact (Preadditive.neg_comp (𝟙 _) (parameterMark 1).hom).trans
    (congrArg Neg.neg (CategoryTheory.Category.id_comp _))

private theorem parameterIdentity_ne_neg : (𝟙 E : E ⟶ E) ≠ -𝟙 E := by
  intro sign
  let e : E ≅ unitModule overlapScheme := P.mapIso (parameterMark 0) ≪≫
    P.mapIso (RealizationFamilies.unitModulePullbackIso (localMap 0)) ≪≫
      RealizationFamilies.unitModulePullbackIso overlapToTwo
  have hu := congrArg (fun z : E ⟶ E => e.inv ≫ z ≫ e.hom) sign
  simp only [CategoryTheory.Category.id_comp, Preadditive.comp_neg, Preadditive.neg_comp,
    Iso.inv_hom_id] at hu
  let test : Γ(overlapScheme, ⊤) →+* ℚ := overlapToRational.comp (Scheme.ΓSpecIso (.of OverlapRing)).hom.hom
  have bad := congrArg
    (fun z : unitModule overlapScheme ⟶ unitModule overlapScheme =>
      test (z.val.app (op ⊤) (1 : Γ(overlapScheme, ⊤)))) hu
  change test 1 = test (-1) at bad
  norm_num only [map_one, map_neg] at bad

/-- On the actual D(6) test, the wrong parameter transition equates an isomorphism to its negative. -/
theorem badParameterMark_not_overlap :
    ¬ ParameterOverlapSquare (P.map (badParameterMark 0).hom) (R.map (badParameterMark 1).hom) := by
  intro bad
  have good : ParameterOverlapSquare (P.map (parameterMark 0).hom) (R.map (parameterMark 1).hom) :=
    @parameterMark_compatible overlapScheme overlapMap (0 : Fin 2) (1 : Fin 2)
      overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle
  unfold ParameterOverlapSquare at good bad
  have left := congrArg P.map badParameterTwo
  have right := (congrArg R.map badParameterThree).trans R.map_neg
  rw [left, right, fixedTransition_hom, Preadditive.comp_neg] at bad
  rw [fixedTransition_hom] at good
  let u : E ≅ M := P.mapIso (parameterMark 0) ≪≫ fixedTransitionIso
  have hu : u.hom = -u.hom := bad.trans (congrArg Neg.neg good.symm)
  have cancel := congrArg (fun z : E ⟶ M => z ≫ u.inv) hu
  exact parameterIdentity_ne_neg (by simpa only [Preadditive.neg_comp, Iso.hom_inv_id] using cancel)

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
