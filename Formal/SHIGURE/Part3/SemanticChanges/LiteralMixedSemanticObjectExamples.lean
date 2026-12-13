import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedSemanticObjects
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStrictHomFiber
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomExamples

/-! # Actual noninvertible arrows and their strict mixed-model fiber

Theorem 7.6 includes the original proper-domain first projection and every
actual arrow between the same independent endpoints. The strict fiber and
the full semantic-data equivalence recover whole objects and whole arrows,
not just the values chosen in the noninjectivity witness.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedSemanticObjectExamples

open CategoryTheory LiteralMixed LiteralMixedLawExamples LiteralMixedFixedHomExamples

/-- Theorem 7.6 semantic fixture. The common Bool structure fixes the shared sort when interpreting
the projection in the strict endpoint fiber. -/
private abbrev D := NameOnlyBasicExamples.fixedData
/-- The original independent source with proper partial domain. -/
private abbrev A := LiteralMixedPartialExamples.source
/-- The original independent target with full domain and its observation. -/
private abbrev B := LiteralMixedPartialExamples.target true false id

/-- The original raw projection and all its independently proved primitive conditions. -/
def projectionMaps : LawfulVariableMaps arrow D A B :=
  ⟨LiteralMixedPartialExamples.rawH true false id, LiteralMixedComparisonModelExamples.canonical_preserves⟩

/-- The actual proper-domain mixed model in the strict original endpoint fiber. -/
def projectionFiber : StrictEndpointFiber arrow D A B :=
  StrictEndpointFiber.assemble arrow D A B projectionMaps

/-- The strict-fiber model is exactly the original actual canonical comparison fixed model. -/
theorem projectionFiber_model : projectionFiber.val = LiteralMixedComparisonModelExamples.fixedModel := rfl

/-- Reading the whole strict-fiber object returns exactly the original noninvertible actual FixedHom. -/
theorem projectionFiber_hom : strictEndpointHomEquiv arrow D A B projectionFiber = projectionHom :=
  strictEndpointHomEquiv_assemble arrow D A B projectionMaps

/-- Every actual arrow between these endpoints is recovered whole, including arrows not selected by the projection example. -/
theorem arbitrary_hom_roundtrip (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D arrow).obj B)) :
    strictEndpointHomEquiv arrow D A B ((strictEndpointHomEquiv arrow D A B).symm g) = g :=
  strictEndpointHomEquiv_right_inverse arrow D A B g

/-- Every actual model in this strict fiber is recovered as a whole original object. -/
theorem arbitrary_fiber_roundtrip (C : StrictEndpointFiber arrow D A B) :
    (strictEndpointHomEquiv arrow D A B).symm (strictEndpointHomEquiv arrow D A B C) = C :=
  strictEndpointHomEquiv_left_inverse arrow D A B C

/-- The full semantic triple keeps both original endpoints and the actual noninvertible projection arrow. -/
def projectionData : SemanticComparisonData arrow D := ⟨A, B, projectionHom⟩

/-- The full semantic-data equivalence recovers the entire original projection triple. -/
theorem projectionData_roundtrip :
    comparisonSemanticDataEquiv arrow D ((comparisonSemanticDataEquiv arrow D).symm projectionData) = projectionData :=
  comparisonSemanticDataEquiv_right_inverse arrow D projectionData

end SHIGURE.SemanticChanges.LiteralMixedSemanticObjectExamples
