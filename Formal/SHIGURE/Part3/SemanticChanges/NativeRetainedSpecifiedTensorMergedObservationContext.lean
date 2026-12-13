import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorOneReadContext
import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorMergedObservationExample

/-! # Contexts retaining one read and the original specified partial operation -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.MergedObservationExample

/-- Extract the total names of the specified merging program to test support of the chosen read in
Setup 7.1. -/
private abbrev ambientNames :=
  RawShared.namesTotal (P := targetTheory) mergedNames

namespace Retained

/-- Keep the chosen original total read, all carrier sorts and all specified diagrams. -/
def retainRead (P : Presentation ℚ) (o : P.signature.Total) : Context P where
  total := TensorTheory.OneReadContext.context P.totalTheory o
  relations := Set.univ
  partials := Set.univ
  relationInputs _ s _ := TensorTheory.OneReadContext.retainsSort (P := P.totalTheory) o s
  partialInputs _ s _ := TensorTheory.OneReadContext.retainsSort (P := P.totalTheory) o s
  partialOutput p :=
    TensorTheory.OneReadContext.retainsSort (P := P.totalTheory) o (P.partialArity p.val).output

/-- The source context keeps the selected read and the original specified partial declaration. -/
abbrev U : Context sourceTheory := retainRead sourceTheory true
/-- The target context keeps the corresponding read and the original specified partial declaration. -/
abbrev V : Context targetTheory := retainRead targetTheory true

/-- The same original interpretation respects these two contexts, including their relation and partial names. -/
theorem admissible : Supported mergingProgram U V where
  programs := TensorTheory.OneReadContext.supported mergingProgram.program ambientNames rfl true
  relationNames _ := Set.mem_univ _
  partialNames _ := Set.mem_univ _

/-- The original representative restricted along the two concrete contexts. -/
def selected : Interpretation U.selected V.selected :=
  restrictRepresentative mergingProgram U V admissible

/-- The signature in which the retained read is evaluated on both models. -/
abbrev observationSignature := U.selected.totalTheory.signature

/-- The source name assignment for the retained observation. -/
def sourceReadNames : SignatureNames observationSignature U.selected.signature :=
  U.selected.names

/-- Restrict the merged total names to the read indexed by true, giving the target observation names
for Construction 7.5. -/
private def selectedTotalNames :
    SignatureNames U.selected.totalTheory.signature V.selected.totalTheory.signature :=
  TensorTheory.OneReadContext.names (P := sourceTheory.totalTheory)
    (Q := targetTheory.totalTheory) ambientNames true

/-- The target name assignment obtained by transporting the same observation through the original interpretation. -/
def targetReadNames : SignatureNames observationSignature V.selected.signature :=
  V.selected.names.comp selectedTotalNames

/-- The restricted representative uses the original read at its retained name. -/
theorem selected_substitution :
    selected.program.toSubstitution = TensorTheory.Substitution.ofNames selectedTotalNames :=
  TensorTheory.OneReadContext.restricted_substitution mergingProgram.program ambientNames rfl true

/-- Compare the restricted original program and the corresponding names of the retained read. -/
def comparison :
    TensorTheory.ComparisonWitness
      (selected.comp (RawShared.namesInterpretation (P := U.selected) sourceReadNames)).program
      (RawShared.namesInterpretation (P := V.selected) targetReadNames).program := by
  apply Classical.choice
  apply TensorTheory.RetainedPointwise.equivalent_of_programs
  change selected.program.toSubstitution.comp (TensorTheory.Substitution.ofNames
      (RawShared.namesTotal (P := U.selected) sourceReadNames)) =
    TensorTheory.Substitution.ofNames (RawShared.namesTotal (P := V.selected) targetReadNames)
  rw [selected_substitution]
  apply TensorTheory.subst_ext_pointwise
    (i := (TensorTheory.Substitution.ofNames (k := ℚ) selectedTotalNames).comp
      (TensorTheory.Substitution.ofNames (RawShared.namesTotal (P := U.selected) sourceReadNames)))
    (j := TensorTheory.Substitution.ofNames (k := ℚ)
      (RawShared.namesTotal (P := V.selected) targetReadNames)) rfl
  · intro o
    exact TensorTheory.comp_names_inner_total
      (TensorTheory.Substitution.ofNames (k := ℚ) selectedTotalNames)
      (RawShared.namesTotal (P := U.selected) sourceReadNames) o
  · intro q
    exact nomatch q

end Retained

open Retained

/-- Both original contexts drop the zero read and keep the original specified partial declaration. -/
theorem merged_retained_read_and_partial :
    Declaration.total false ∉ U.total.kept ∧ Declaration.total false ∉ V.total.kept ∧
      () ∈ U.partials ∧ () ∈ V.partials :=
  ⟨TensorTheory.OneReadContext.dropsOtherRead (P := sourceTheory.totalTheory) true false
      Bool.false_ne_true,
    TensorTheory.OneReadContext.dropsOtherRead (P := targetTheory.totalTheory) true false
      Bool.false_ne_true, Set.mem_univ _, Set.mem_univ _⟩

/-- Keeping the zero read in place of the chosen target read fails original program support. -/
theorem merged_retained_wrong_target_unsupported :
    ¬ Supported mergingProgram U (retainRead targetTheory false) :=
  fun h => TensorTheory.OneReadContext.unsupported mergingProgram.program ambientNames rfl true false
    (show ambientNames.onTotal true ≠ false from Bool.false_ne_true.symm) h.programs

/-- The supported restriction still merges the original state and fixed result sorts. -/
theorem merged_retained_sorts_not_injective : ¬ Function.Injective selected.program.onSort := by
  rw [selected_substitution]
  intro injective
  exact Bool.false_ne_true (injective (a₁ := false) (a₂ := true) rfl)

end SHIGURE.SemanticChanges.TensorTheory.Specified.MergedObservationExample
