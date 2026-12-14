import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingShapeRetainedStateSections

/-! # Evaluate the retained fixed state in the original scheme-indexed displays -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open CategoryTheory SemanticChanges NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {G : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{v,u}}

/-- A Boolean observation true at every coefficient defines a natural evaluation for Construction
8.8 on any family of records. -/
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

/-- The original and proper reduct have the same observed value at the
given test. Both display routes may use this square when their functors have
the corresponding object readouts. -/
def retainedStateEvaluationSquare (S : Coefficients) {C : Type u} [Category.{v} C]
    {F H : C ⥤ Discrete Bool}
    (original : ∀ x, F.obj x = Discrete.mk (retainedStateValue S))
    (restricted : ∀ x, H.obj x = Discrete.mk (restrictedStateValue S)) : F ≅ H :=
  NatIso.ofComponents
    (fun x => eqToIso ((original x).trans
      ((congrArg Discrete.mk ((retainedStateValue_true S).trans
        (restrictedStateValue_true S).symm)).trans (restricted x).symm)))
    (fun _ => Subsingleton.elim _ _)

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
