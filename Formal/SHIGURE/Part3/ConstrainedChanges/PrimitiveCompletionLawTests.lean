import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveFixedDiagramCompletion
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveQuotientCompletionExamples

/-! # Independent diagram and completion Laws on the original Boolean models

API examples for diagram completion in Definition 8.11 and Theorem 8.12.
Two Boolean states distinguish a constant from the identity even on
a diagram whose indexing category has one object.

## Implementation notes

Replace the identity by a collapse at a single vertex to test the diagram
laws. For the fixed square, keep both maps constant and vary the target value.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PrimitiveCompletionLawExamples
open CategoryTheory SemanticChanges PrimitiveDiagramDataExamples PrimitiveQuotientCompletionExamples
open SetTotalIsoExamples TotalComparisonSquareBasicExamples

/-- Fixture for Definition 8.11 and Theorem 8.12 (diagram completion).
Prescribe the same actual Boolean model at the single fixed vertex. -/
def prescribed : Discrete PUnit ⥤ Model booleanTheory :=
  (Functor.const (Discrete PUnit)).obj booleanModel

/-- Fixture for Definition 8.11 and Theorem 8.12 (diagram completion).
The fixed identification is the identity on the genuine constant diagram. -/
def fixedIdentity : PrimitiveFixedCompletionData booleanTheory (𝟭 (Discrete PUnit)) prescribed :=
  ⟨readPrimitiveFixedDiagram booleanTheory prescribed, fun _ => Iso.refl booleanModel⟩

/-- Fixture for Definition 8.11 and Theorem 8.12 (diagram completion).
Keep the same full fixed isomorphism while collapsing the diagram's identity edge. -/
def fixedCollapse : PrimitiveFixedCompletionData booleanTheory (𝟭 (Discrete PUnit)) prescribed :=
  ⟨wrongFixedIdentity, fun _ => Iso.refl booleanModel⟩

/-- API example for Definition 8.11 and Theorem 8.12 (diagram completion).
The identity diagram satisfies every primitive and fixed equation. -/
theorem fixedIdentity_laws : fixedIdentity.Laws := by
  refine ⟨readPrimitiveFixedDiagram_laws booleanTheory prescribed, ?_⟩
  intro q r f
  rfl

/-- API example for Definition 8.11 and Theorem 8.12 (diagram completion).
The original diagram identity fails even with an invertible fixed comparison. -/
theorem fixedCollapse_not_laws : ¬ fixedCollapse.Laws :=
  fun law => wrongFixedIdentity_not_laws law.diagram

/-- API example for Definition 8.11 and Theorem 8.12 (diagram completion).
The actual constant total diagram retains its original primitive quotient identities. -/
theorem quotientIdentity_laws :
    (readPrimitiveQuotientDiagram ((Functor.const (Discrete PUnit)).obj booleanTotal)).Laws :=
  readPrimitiveQuotientDiagram_laws _

/-- Fixture for Definition 8.11 and Theorem 8.12 (diagram completion).
Replace the identity at the very same total vertex by the noninvertible collapse class. -/
def quotientCollapse : PrimitiveQuotientDiagramData (J := Discrete PUnit) where
  theory _ := booleanTheory
  model _ := booleanModel
  edge _ := PrimitiveChangeQuotient.ofTotalHom changeFalse

/-- API example for Definition 8.11 and Theorem 8.12 (diagram completion).
The primitive quotient retains enough information to reject that collapse. -/
theorem quotientCollapse_not_laws : ¬ quotientCollapse.Laws := by
  intro law
  have h := quotientCollapse.actualEdge_identity law (.mk PUnit.unit)
  change (PrimitiveChangeQuotient.ofTotalHom changeFalse).toTotalHom = 𝟙 booleanTotal at h
  rw [PrimitiveChangeQuotient.toTotalHom_ofTotalHom] at h
  apply changeFalse_not_isIso
  rw [h]
  infer_instance

/-- API example for Definition 8.11 and Theorem 8.12 (diagram completion).
Opposite Boolean constants support the original nonidentity fixed state comparison. -/
theorem totalOpposite_laws : sourceData.totalData.Laws :=
  sourceData.totalLaws sourceData_laws

/-- API example for Definition 8.11 and Theorem 8.12 (diagram completion).
Keeping both constants false breaks the fixed state square on the total completion. -/
theorem totalSame_not_laws : ¬ wrongFixedData.totalData.Laws :=
  fun law => wrongFixedData_not_laws ⟨quotientDiagram_laws changeFalse, law.fixed⟩

end SHIGURE.ConstrainedChanges.PrimitiveCompletionLawExamples
