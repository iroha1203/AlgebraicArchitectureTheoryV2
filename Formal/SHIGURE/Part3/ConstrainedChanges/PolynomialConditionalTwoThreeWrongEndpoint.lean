import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOrdinaryEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalQuadraticParameterSign

/-! # The two whole local identifications with the wrong parameter sign on D(3) -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- Both local maps are whole model isomorphisms to the original fixed model.
Only D(3) uses the additional lawful parameter-sign automorphism. -/
def wrongFixedModelIso (r : Fin 2) :
    localData.obj r ≅ globalModel.pullback (localCover.f r) := by
  classical
  exact if r = 0 then (localModelIso r).symm else
    (localModelIso r).symm ≪≫
      (sheafPolynomialModelPullback (localCover.f r)).mapIso quadraticParameterSignIso

/-- The second local family has the same independent fixed endpoint, with whole lawful local identifications. -/
def wrongFixedEndpoint (r : Fin 2) :
    SheafPolynomialEndpointIso (Interpretation.identity theory) (localData.obj r)
      (globalModel.pullback (localCover.f r)) :=
  polynomialOrdinaryEndpoint (wrongFixedModelIso r)

/-- The full endpoint isomorphism reads exactly the already detected wrong parameter mark. -/
theorem wrongFixedEndpoint_parameter (r : Fin 2) :
    (wrongFixedEndpoint r).onSort SortName.parameter = badParameterMark r := by
  classical
  unfold wrongFixedEndpoint wrongFixedModelIso badParameterMark
  by_cases hr : r = 0
  · simp only [if_pos hr, polynomialOrdinaryEndpoint_onSort, parameterMark]
  · rw [if_neg hr, if_neg hr]
    apply Iso.ext
    simp only [polynomialOrdinaryEndpoint_onSort, Functor.mapIso_trans,
      Iso.trans_hom, Functor.mapIso_hom]
    change (parameterMark r).hom ≫
        ((sheafPolynomialModelPullback (localCover.f r)).mapIso quadraticParameterSignIso).hom.onSort
          SortName.parameter =
      (-𝟙 _) ≫ (parameterMark r).hom
    rw [quadraticParameterSign_pullback, Preadditive.comp_neg, Preadditive.neg_comp,
      Category.id_comp]
    exact CategoryTheory.Category.comp_id (-(parameterMark r).hom)

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
