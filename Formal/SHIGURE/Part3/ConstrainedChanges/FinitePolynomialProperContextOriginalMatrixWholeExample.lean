import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialProperContextOriginalMatrix

/-! # The original modulo-four sign does not extend to a whole comparison -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialTotalTerminals PolynomialIndexedOriginalDiagrams
  PolynomialIndexedProperContextExample PolynomialIndexedNativeComparisons
  FinitePolynomialConditionalAffine

/-- Fix a single translation in Definition 8.5 to isolate the effect of changing the source
identification modulo four. -/
private abbrev I := Discrete PUnit.{1}

local notation "P" => fun _ : I => finiteSpec
local notation "Q" => finiteSpec.shape
local notation "same" => fun _ : I => (rfl : finiteSpec.shape = finiteSpec.shape)
local notation "T" => constantOriginalDiagramIndex finiteSpec I
local notation "F" => FinitePolynomialConditional.endpoint (R := ZMod 4) (P) (Q) (same) (T)
  properMatrixEdge EndpointChoice.source

/-- Use the constant index action modulo four to test whether the source sign extends to a diagram
comparison in Construction 8.8. -/
local instance properMatrixWholeGroupoid :
    Groupoid (IndexedSemanticDiagram (P) (R := ZMod 4)) :=
  indexedSemanticGroupoid (R := ZMod 4) (P) (Q) (same) (T)

/-- The identity identification comes from the whole comparison of
the same original modulo-four record. -/
theorem properMatrixOriginal_identity_whole :
    ((show Comparison (T).theory.toTheoryIndex ((T).nativeData (R := ZMod 4))
        properMatrixRecord properMatrixRecord from 𝟙 properMatrixRecord).vertexIso false).hom =
      (properModFourIdentification false).hom :=
  rfl

/-- A diagram automorphism inducing the prescribed sign would link the two source markings, allowing
Construction 8.8 to compare their evaluations. -/
private def signComparisonInFiber (γ : properMatrixRecord ⟶ properMatrixRecord)
    (sign : (γ.vertexIso false).hom = (properModFourIdentification true).hom) :
    properMatrixOriginalRecord true ⟶ properMatrixOriginalRecord false := by
  refine endpointFiberHom (F) ((F).obj properMatrixRecord) γ ?_
  refine endpointIsoOfShape_comparison (P) (Q) (same) (T) properMatrixEdge
    EndpointChoice.source properMatrixRecord γ (properModFourIdentification true)
    (properModFourIdentification false) ?_
  change (γ.vertexIso false).hom ≫ 𝟙 _ = (properModFourIdentification true).hom
  exact (Category.comp_id _).trans sign

/-- The external sign changes the original admissibility value, so
no whole comparison of this original record can induce that sign. -/
theorem properMatrixOriginal_sign_not_whole (γ : properMatrixRecord ⟶ properMatrixRecord) :
    (γ.vertexIso false).hom ≠ (properModFourIdentification true).hom := by
  intro sign
  have values :
      ((properMatrixOriginalEvaluation).obj (properMatrixOriginalRecord true)).as =
        ((properMatrixOriginalEvaluation).obj (properMatrixOriginalRecord false)).as :=
    Discrete.eq_of_hom ((properMatrixOriginalEvaluation).map (signComparisonInFiber γ sign))
  obtain ⟨accepted, rejected⟩ := properMatrixOriginal_identity_and_sign
  exact rejected (values.symm ▸ accepted)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
