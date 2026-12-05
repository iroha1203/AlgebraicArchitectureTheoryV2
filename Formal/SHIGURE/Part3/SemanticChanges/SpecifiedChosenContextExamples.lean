import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedChosenContextData
import Formal.SHIGURE.Part3.SemanticChanges.TensorPredicateExamples

/-! # A specified partial-name test for the original identification family

Both unary partial operations have the same total context and type, but the
existing rational model evaluates them differently. Keeping the original
identification's translated partial name is therefore indispensable.
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory.Specified.ChosenContextExamples
open UnaryContextExample

/-- Change the partial-name interpretation while leaving every total program fixed. -/
def namedInterpretation (swap : Bool) : Interpretation theory theory := {
  Interpretation.id theory with
  partialOp n := if swap then (match n with | .p => .q | .q => .p) else n
  partialInputs _ := List.map_id _
  partialOutput _ := rfl }

/-- The same typed representative has a literal comparison with itself. -/
private def selfComparison (swap : Bool) :
    Comparison (namedInterpretation swap) (namedInterpretation swap) where
  program := {
    sorts := rfl
    total := fun f => nomatch f
    quantity := fun q => nomatch q }
  relations := rfl
  partials := rfl

/-- The identity comparison uses no absent total primitive. -/
private def unitComparison : Comparison (Interpretation.id theory) (Interpretation.id theory) where
  program := {
    sorts := rfl
    total := fun f => nomatch f
    quantity := fun q => nomatch q }
  relations := rfl
  partials := rfl

/-- Identity composition retains the literal relation and partial names. -/
private def compositionComparison : Comparison (Interpretation.id theory)
    ((Interpretation.id theory).comp (Interpretation.id theory)) where
  program := {
    sorts := rfl
    total := fun f => nomatch f
    quantity := fun q => nomatch q }
  relations := rfl
  partials := rfl

/-- A nonempty original identification family with unchanged principal representatives. -/
def choices (swap : Bool) : ChosenContextInterpretations ℚ (Discrete Unit) where
  presentation _ := theory
  rep _ := Interpretation.id theory
  unit _ := unitComparison
  composition _ _ := compositionComparison
  identificationIndex := Unit
  identificationSource _ := ⟨()⟩
  identificationTarget _ := ⟨()⟩
  identificationLeft _ := namedInterpretation swap
  identificationRight _ := namedInterpretation swap
  identification _ := selfComparison swap

/-- The empty total language retains its unique sort and every written primitive tree. -/
private theorem identity_supported : Supported (Interpretation.id theory) (keep .p) (keep .p) where
  programs := {
    sorts := fun s => ⟨s, rfl⟩
    total := fun f => nomatch f
    quantity := fun q => nomatch q
    laws := fun l => nomatch l }
  relationNames r := nomatch r.val
  partialNames p := p.property

/-- The actual context subtype is inhabited when the original identification retains p. -/
def retainedContext : (choices false).ContextFamily := by
  refine ⟨fun _ => keep .p, ?_⟩
  refine ⟨fun _ => identity_supported, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact ⟨(fun f => nomatch f), (fun q => nomatch q)⟩
  · intro i m n f g; exact ⟨(fun f => nomatch f), (fun q => nomatch q)⟩
  · intro a; exact identity_supported
  · intro a; exact identity_supported
  · intro a; exact ⟨(fun f => nomatch f), (fun q => nomatch q)⟩

/-- Changing only the original identification's partial names destroys membership in the same context family. -/
theorem identification_detects_partial_name :
    Nonempty {U : (choices false).ContextFamily // U.val = fun _ => keep .p} ∧
      ¬ Nonempty {U : (choices true).ContextFamily // U.val = fun _ => keep .p} := by
  refine ⟨⟨⟨retainedContext, rfl⟩⟩, ?_⟩
  rintro ⟨⟨U, same⟩⟩
  have bad := (U.property.identificationLeft ()).partialNames
  rw [same] at bad
  have impossible := bad ⟨.p, rfl⟩
  exact UnaryContextExample.same_total_context_distinct_partial_values.2.1 impossible

/-- The retained declarations act on the actual rational model with its original partial maps. -/
def retainedModel : Models (keep .p).selected scalars :=
  (pullback (keep .p).inclusion scalars).obj model

/-- The original model distinguishes p from q although their total contexts agree. -/
theorem original_partial_values : atOne .p = 1 ∧ atOne .q = 0 :=
  UnaryContextExample.same_total_context_distinct_partial_values.2.2.2

end SHIGURE.SemanticChanges.TensorTheory.Specified.ChosenContextExamples
