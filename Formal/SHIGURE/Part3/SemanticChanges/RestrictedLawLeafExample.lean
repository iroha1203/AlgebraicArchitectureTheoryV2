import Formal.SHIGURE.Part3.SemanticChanges.DeclarationContextFamily

/-! # Two identical sequents with distinct named leaves

Both representatives have the identity primitive translation. They discharge
the same source Law with different required target names. Full restriction
preserves the selected leaf of each representative.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.RestrictedLawLeafExample

/-- One sort without nonlogical primitives. -/
def signature : Signature where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity n := nomatch n
  relInputs n := nomatch n
  partialArity n := nomatch n
  quantityArity n := nomatch n

/-- Both required names have this same closed sequent. -/
def statement : Law signature := ⟨[], .truth, .truth⟩

/-- L₀ and L₁ are distinct declarations of the same required Law. -/
inductive Label
  | L₀ | L₁

/-- Both names are retained even though their statements coincide. -/
def presentation : PrimitivePresentation where
  signature := signature
  laws := ⟨Label, fun _ => statement, fun _ => .required⟩
  derived _ h := nomatch h

/-- Select the target Law leaf used for preservation of the source Law. -/
def representative (n : Label) : Interpretation presentation.theory presentation.theory :=
  { Interpretation.identity presentation.theory with
    preserves := fun _ => Derivation.required (T := presentation.theory) ⟨n, rfl⟩ }

/-- The two representatives use precisely the same primitive translation. -/
theorem sameTranslation : (representative .L₀).translation = (representative .L₁).translation := rfl

/-- The full context retains both required names of the closed sequent. -/
abbrev fullContext := DeclarationContext.full presentation

/-- Select the whole vocabulary by the public representative restriction. -/
def restricted (n : Label) :=
  restrictedInterpretation (representative n) fullContext fullContext
    (full_translationContextPair (representative n))

/-- Inspect preservation of the same source name in both representatives. -/
def source : (DeclarationContext.Selected.theory fullContext).LawName :=
  ⟨⟨.L₀, Set.mem_univ _⟩, rfl⟩

/-- The ordered record really consists of the chosen named leaf. -/
theorem preservedLeaf (n : Label) :
    SelectedInterpretation.recordSelected fullContext ((restricted n).preserves source) =
      RecordedDerivation.node statement (.required n) [] := by
  exact restrictedInterpretation_preserves_record (representative n) fullContext fullContext
    (full_translationContextPair (representative n)) source

/-- The full-restriction operation distinguishes the two input proof trees. -/
theorem differentRestrictedLeaves :
    (restricted .L₀).preserves source ≠ (restricted .L₁).preserves source := by
  intro e
  have records := congrArg (SelectedInterpretation.recordSelected fullContext) e
  rw [preservedLeaf, preservedLeaf] at records
  cases records

end SHIGURE.SemanticChanges.RestrictedLawLeafExample
end
