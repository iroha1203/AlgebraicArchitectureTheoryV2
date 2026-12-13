import Formal.SHIGURE.Part3.ConstrainedChanges.NativeRecordTransportCompletion
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeRecordPathExamples

/-! # Projection in the triangle completion of Construction 8.17

The projection retains its Boolean witness and has a valid lift which
fails operation preservation.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion

open CategoryTheory SHIGURE.SemanticChanges VariableNativeRecords

namespace ProjectionExample

open NativeTransportExamples

/-- The original noninvertible projection, before its independent admission tests. -/
def entry : Entry theory theory :=
  ⟨Interpretation.identity theory, ⟨source.obj, target.obj, fun _ z => z.1⟩⟩

/-- The projection's primitive tests come from its original actual model arrow. -/
theorem primitive_tests : entry.change.rawPrimitivePreserves :=
  entry.change.preserves_of_hom source.property target.property projection (fun _ _ => rfl)

/-- A discrete original Boolean witness is retained independently of the semantic projection. -/
def admitted (b : Bool) : Adm NativeRecordPathExamples.marks (fun _ => True) :=
  ⟨record NativeRecordPathExamples.marks entry ⟨b⟩,
    ⟨source.property, target.property, primitive_tests, trivial⟩⟩

/-- Whole recovery retains the original interpretation, both models and the noninvertible H. -/
theorem original_recovery (b : Bool) :
    original NativeRecordPathExamples.marks (admitted b).obj = entry := rfl

/-- The valid nonpreserving lift constructs a genuine completion for the original record. -/
def completion (b : Bool) : Completion (admitted b) () Set.univ :=
  ofLift (admitted b) () Set.univ (fun z => lift z.val) (fun _ => rfl)

/-- Normalization preserves the complete valid lift on every original visible state. -/
theorem whole_lift_recovery (b : Bool) :
    (FixedTransportCompletion.normalize (completion b)).map =
      asHom (fun z : (Set.univ : Set Bool) => lift z.val) :=
  normalize_ofLift (admitted b) () Set.univ (fun z => lift z.val) (fun _ => rfl)

/-- A constant false lift fails the original triangle equation at the state true. -/
theorem wrong_lift_rejected :
    ¬ ∀ z : (Set.univ : Set Bool), entry.change.f () (false, false) = z.val := by
  intro h
  exact Bool.false_ne_true (h ⟨true, Set.mem_univ _⟩)

/-- The lift accepted by the original triangle still fails the primitive operation equation. -/
theorem accepted_lift_not_preserving :
    ¬ ∀ z : Bool, lift (target.obj.total () (Assignment.cons z Assignment.empty)) =
      source.obj.total () (Assignment.cons (lift z) Assignment.empty) :=
  lift_not_preserving

end ProjectionExample

end SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion
