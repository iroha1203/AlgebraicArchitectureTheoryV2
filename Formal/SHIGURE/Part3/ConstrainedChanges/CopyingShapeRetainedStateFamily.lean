import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingShapeRetainedStateEvaluation

/-! # The same original and restricted Copying families with actual retained-state evaluation -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open CategoryTheory CategoryTheory.Limits SemanticChanges
open NativeDecoratedTransport SingletonCompletionSelectorData
open scoped CategoryTheory.Pseudofunctor.StrongTrans

set_option cleanup.letToHave false in
/-- Evaluate the kept state on the actual source and proper reduct of the
same original primitive completions, before making their strict displays. -/
def jointRetainedStateFamily :=
  overIntegerSchemes
    (data retainedRecords) (data restrictedRecords)
    (parameters originalContext) (witness originalContext) (fiberNatural originalContext)
    (coherent retainedRecords) (coherent restrictedRecords)
    (fun _ _ => parameterHomHEq _ _) (fun {_ _ _} _ _ _ => parameterHomHEq _ _)
    retainedAdmitted restrictedAdmitted (fun {_ _} _ _ _ => trivial)
    (fun {_ _} _ _ _ => trivial) (fun _ _ _ => trivial)
    values values values values
    retainedFixedStateEvaluation restrictedFixedStateEvaluation
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun S => NatIso.ofComponents
      (fun _ => eqToIso (congrArg Discrete.mk
        ((retainedStateValue_true S).trans (restrictedStateValue_true S).symm)))
      (by
        intros
        change (_ : Discrete.mk (retainedStateValue S) ⟶ Discrete.mk (restrictedStateValue S)) = _
        exact Subsingleton.elim _ _))
    (fun _ => Iso.refl _)

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
