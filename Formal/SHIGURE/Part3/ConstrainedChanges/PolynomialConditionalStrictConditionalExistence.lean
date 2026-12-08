import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalStrictWholeReadback

/-! # Strict conditional solutions over exactly the original fixed record -/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory SemanticChanges

/-- At the same original fixed record, the existence of a strict conditional
solution is equivalent to the existence of an independent conditional
solution. The strict witness collapses to the original fixed record. -/
theorem strictEvaluatedPresentation_exists_over
    {C A E : Type*} [Groupoid C] [Category A] (change : C ⥤ ChangeGroupoid A)
    (side : EndpointChoice) (fixed : ModelGroupoid A)
    (evaluation : RecordEndpointFiber change side fixed ⥤ Discrete E) (V : Set E)
    (record : RecordEndpointFiber change side fixed) :
    let presentation := strictEndpointPresentation change side fixed
    let strict := evaluatedPresentation presentation evaluation V
    (∃ x : EvaluatedFiber (presentation.functor ⋙ evaluation) V,
      (strict.functor.obj x).fst = record) ↔ ∃ x : EvaluatedFiber evaluation V, x.fst = record := by
  let strict := evaluatedPresentation (strictEndpointPresentation change side fixed) evaluation V
  constructor
  · rintro ⟨x, same⟩
    exact ⟨strict.functor.obj x, same⟩
  · rintro ⟨x, same⟩
    refine ⟨strict.inverse.obj x, ?_⟩
    have recovered := strictEvaluatedPresentation_recover_obj change side fixed evaluation V x
    exact (congrArg (fun y : EvaluatedFiber evaluation V => y.fst) recovered).trans same

end SHIGURE.ConstrainedChanges
