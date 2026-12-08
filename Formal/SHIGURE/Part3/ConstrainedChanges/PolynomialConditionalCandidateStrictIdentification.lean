import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily

/-! # The same endpoint identification through candidate evaluation and strictification -/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory SemanticChanges

/-- Evaluating a fixed candidate and then choosing and collapsing its strict
representative recovers the candidate's original α. In the strict object α
is stored in the comparison from the retained record to the displayed arrow. -/
theorem candidateStrictPresentation_identification
    {C D A : Type*} [Groupoid C] [Groupoid D] [Category A] (e : C ≌ D)
    (change : D ⥤ ChangeGroupoid A) (side : EndpointChoice) (fixed : ModelGroupoid A)
    (x : EndpointFiber (e.functor ⋙ (change ⋙ side.functor A)) fixed) :
    let actual := (candidateEndpointComparison e (change ⋙ side.functor A) fixed).obj x
    let strict := strictEndpointPresentation change side fixed
    (strict.functor.obj (strict.inverse.obj actual)).iso = x.iso := by
  let actual := (candidateEndpointComparison e (change ⋙ side.functor A) fixed).obj x
  let expanded := (expandEndpointFiber change side fixed).obj actual
  let displayed := expandedActualFiber change side fixed expanded
  change (side.functor A).mapIso
      (Iso.refl (change.obj actual.fst) ≪≫ strictifyChangeIso side fixed displayed) ≪≫
        eqToIso (strictifyChange_endpoint side fixed displayed) = x.iso
  rw [Iso.refl_trans]
  exact strictifyChangeIso_endpoint side fixed displayed

end SHIGURE.ConstrainedChanges
