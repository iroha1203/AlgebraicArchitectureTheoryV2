import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentGatedRecord

/-! # A second lawful original record with identity generators -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateIndexedExecution
open ActualModelExamples SheafPolynomialTwoThreeDescentExamples

attribute [local instance] chartNativeGroupoid

/-- Keep the original models and prescribed marks, and use the identity state
map through the actual identity interpretation on each parallel generator. -/
def chartIdentityRecord (i : Fin 2) : IndependentMarkedDiagram stateSpec (chartBase i) :=
  { chartRecord i with
    edge := fun _ => (SheafPolynomialHom.id (localModel i)).toIdentityChange
    sharedComm _ s h := (Set.notMem_empty s h).elim }

/-- The two identity generator images obey the actual original named relation. -/
theorem chartIdentityRecord_law (i : Fin 2) : (chartIdentityRecord i).OriginalRelations :=
  PolynomialCandidateNativeDescentGate.namedParallelPaths_of_equal_generators
    (chartIdentityRecord i).originalEdges rfl

/-- The alternative is an actual object of the same original marked groupoid. -/
abbrev chartIdentityObject (i : Fin 2) : chartObject i :=
  ⟨Discrete.mk (), ⟨chartIdentityRecord i, chartIdentityRecord_law i⟩⟩

/-- The alternative has the same original source and the same signed external
identification as the collapse. This is its object before admission. -/
def chartIdentityEndpoint (i : Fin 2) :
    RecordEndpointFiber (chartEdge i) .source (chartFixedTarget i) :=
  endpointFiberObj (chartEdge i ⋙ EndpointChoice.source.functor _)
    (chartFixedTarget i) (chartIdentityObject i) (Core.isoMk (chartNativeAlpha i))

/-- The original indexed readout of the chosen generator recovers the native
arrow of the independently supplied lawful diagram. -/
theorem chartEdge_originalGenerator (i : Fin 2) (A : IndependentMarkedDiagram stateSpec (chartBase i))
    (law : A.OriginalRelations) :
    (chartEdge i).obj ⟨Discrete.mk (), ⟨A, law⟩⟩ =
      SemanticChanges.change _ (A.originalEdges.map collapseEdge.2.2) :=
  congrArg (fun h : A.originalVertex collapseEdge.1 ⟶ A.originalVertex collapseEdge.2.1 =>
    SemanticChanges.change _ h)
    ((A.originalExecution_path law collapseEdge.2.2.toPath).trans
      (Paths.lift_toPath A.originalEdges collapseEdge.2.2))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
