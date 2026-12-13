import Formal.SHIGURE.Part3.ConstrainedChanges.StrictDiagramCompletion

/-! # Testing strictness with two identifications of the same fixed diagram

In Theorem 8.12 the specified identification is part of the completion.
The identity and the transposition on the same two-element set distinguish
strictness from equality of the underlying diagrams.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits

/-- Fixed Bool data for the positive and negative strictness examples of Theorem 8.12. -/
private abbrev boolFixedDiagram : Discrete PUnit ⥤ Type :=
  (Functor.const (Discrete PUnit)).obj Bool

/-- The nonidentity fixed identification used to test strictness in Theorem 8.12. -/
private def boolTwist : boolFixedDiagram ≅ boolFixedDiagram :=
  NatIso.ofComponents (fun _ => Equiv.toIso ({ toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not, right_inv := Bool.not_not } : Bool ≃ Bool)) (by intro i j f; simp)

/-- A genuine set-valued completion with the identity fixed identification is strict. -/
theorem bool_identity_completion_strict :
    IsStrictDiagramCompletion (𝟭 (Discrete PUnit)) boolFixedDiagram
      (diagramCompletionObj _ _ boolFixedDiagram (Functor.leftUnitor _)) := by
  exact ⟨rfl, rfl⟩

/-- A nonidentity fixed identification is real completion data and is not strict. -/
theorem bool_twisted_completion_not_strict :
    ¬ IsStrictDiagramCompletion (𝟭 (Discrete PUnit)) boolFixedDiagram
      (diagramCompletionObj _ _ boolFixedDiagram
        (Functor.leftUnitor _ ≪≫ boolTwist)) := by
  rintro ⟨h, e⟩
  cases h
  have q := congrArg (fun z => z.hom.app (Discrete.mk PUnit.unit) false) e
  change true = false at q
  cases q

end SHIGURE.ConstrainedChanges
