import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-! # Recovering the comparison over the original endpoint fiber

## Implementation notes

Compare the first projections of the evaluated fibers as functors.
This formulation avoids transporting individual Hom types along
the equalities on their two endpoint objects.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory CategoryTheory.Limits

/-- Corollary 8.9. The equivalence on evaluated records lies
strictly over the specified comparison of endpoint fibers. -/
def evaluatedRecoveryOver {X Y M Z : Type*} [Groupoid X] [Groupoid Y] [Category M]
    (e : X ≌ Y) (F : Y ⥤ M) (a : M) (E : EndpointFiber F a ⥤ Discrete Z) (V : Set Z) :
    let L := candidateEndpointComparison e F a
    let B := Discrete.functor (fun v : V => Discrete.mk v.val)
    {C : EvaluatedFiber (L ⋙ E) V ≌ EvaluatedFiber E V //
      C.functor ⋙ CategoricalPullback.π₁ E B = CategoricalPullback.π₁ (L ⋙ E) B ⋙ L} := by
  intro L B
  let C : EvaluatedFiber (L ⋙ E) V ⥤ EvaluatedFiber E V :=
    pullbackMap L (𝟭 _) (𝟭 _) (Iso.refl _) (Iso.refl _)
  letI : C.IsEquivalence := candidateConditionalComparison_isEquivalence e F a E V
  exact ⟨C.asEquivalence, rfl⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
