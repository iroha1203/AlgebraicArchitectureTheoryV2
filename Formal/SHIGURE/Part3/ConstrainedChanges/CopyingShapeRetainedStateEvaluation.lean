import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingShapeRetainedStateSections

/-! # Evaluate the retained fixed state in the original scheme-indexed displays -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open CategoryTheory SemanticChanges NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {G : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{v,u}}

private def evaluateFixedState (value : Coefficients → Bool) (nonempty : ∀ S, value S = true) :
    FamilyComparison G (discreteValueFamily values) where
  app S := (Functor.const (G.obj (.mk S))).obj (Discrete.mk (value S))
  naturality {S T} f := NatIso.ofComponents
    (fun _ => eqToIso (congrArg Discrete.mk ((nonempty T).trans (nonempty S).symm))) (by
      intros
      change (_ : Discrete.mk (value T) ⟶ Discrete.mk (value S)) = _
      exact Subsingleton.elim _ _)
  unit S x := by
    change (_ : Discrete.mk (value S) ⟶ Discrete.mk (value S)) = _
    exact Subsingleton.elim _ _
  composition {S T U} f g x := by
    change (_ : Discrete.mk (value U) ⟶ Discrete.mk (value S)) = _
    exact Subsingleton.elim _ _

/-- Evaluate the kept state of the actual transported fixed source diagram
at each test, before the selector is applied. -/
def retainedFixedStateEvaluation : FamilyComparison G (discreteValueFamily values) :=
  evaluateFixedState retainedStateValue retainedStateValue_true

/-- Evaluate the retained state independently on the actual supported
reduct of the fixed diagram at every scheme test. -/
def restrictedFixedStateEvaluation : FamilyComparison G (discreteValueFamily values) :=
  evaluateFixedState restrictedStateValue restrictedStateValue_true

variable {H : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{v,u}}
variable (actual : FamilyComparison G H)

/-- The two native fixed state observations agree under the original supported
context functor by the independently witnessed sections on both sides. -/
def retainedStateEvaluationSquare (S : Coefficients) :
    (retainedFixedStateEvaluation (G := G)).app S ⋙
      (nativeDiscreteJointMap (E := values) (E' := values)
        (fun _ x => x) (fun {_ _} _ _ => rfl)).app S ≅
    actual.app S ⋙ (restrictedFixedStateEvaluation (G := H)).app S :=
  NatIso.ofComponents
    (fun _ => eqToIso (congrArg Discrete.mk
      ((retainedStateValue_true S).trans (restrictedStateValue_true S).symm))) (by
        intros
        change (_ : Discrete.mk (retainedStateValue S) ⟶ Discrete.mk (restrictedStateValue S)) = _
        exact Subsingleton.elim _ _)

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
