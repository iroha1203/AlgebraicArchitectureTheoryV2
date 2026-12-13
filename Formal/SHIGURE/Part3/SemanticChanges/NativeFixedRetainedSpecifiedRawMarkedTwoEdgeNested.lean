import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawMarkedTwoEdgePath
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientNestedSimplex

/-! # Proper nested declarations on both original marked nonflat tensor changes -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked

open CategoryTheory

/-- Remove the original unary relation while retaining the original partial value and all its sorts. -/
def partialContext : Specified.Context theory :=
  { context with
    relations := ∅
    relationInputs := fun r => False.elim r.property }

/-- Drop the relation while keeping the partial operation and original program witnesses to test
proper restriction in Setting 7.1. -/
private def partialContexts : chosen.ContextFamily :=
  ⟨fun _ => partialContext, {
    representative := fun f => {
      programs := (contexts.property.representative f).programs
      relationNames := fun r => False.elim r.property
      partialNames := (contexts.property.representative f).partialNames }
    unit := contexts.property.unit
    composition := contexts.property.composition
    identificationLeft a := nomatch a
    identificationRight a := nomatch a
    identification a := nomatch a }⟩

/-- The empty relation set and unchanged total and partial declarations give the context inclusion
for the nested path test in Theorem 7.7. -/
private theorem inside : partialContexts ≤ contexts := by
  intro i
  exact ⟨le_rfl, Set.empty_subset _, Set.Subset.rfl⟩

/-- The nested change of context strictly drops a relation and retains the marked partial. -/
theorem nestedRetainsPartial :
    () ∈ (contexts.val index).relations ∧ () ∉ (partialContexts.val index).relations ∧
      () ∈ (partialContexts.val index).partials :=
  ⟨Set.mem_univ _, Set.notMem_empty _, Set.mem_univ _⟩

/-- The smaller context keeps the total declarations, so the original shared comparison trees still
supply support in Setting 7.1. -/
private theorem partialTrees {i l : Index} (f : i ⟶ l) :
    ComparisonSupported (kept f)
      (RetainedPointwise.Specified.RawPullbacks.rawContext (sharedNames i) (partialContexts.val i)).total
      (partialContexts.val l).total :=
  sharedTrees f

/-- On the actual mod-four path with both original noninvertible edges, first
restricting the declarations compares with first extending by the nonflat mod-two map.
The comparison lives in the same supported retained target nerve. -/
def actualNonflatNestedPathComparison :=
  (RawCompletion.originalSupportedNestedPaths chosen inside sharedNames (@kept) (@partialTrees)
    (@sharedTrees) (@keptRelations) (@keptPartials) fourScalars sourceData fourToTwo 2).app originalPath

local notation "actualInternalFaceProof" =>
  EvaluatedMixedSimplex.Commutes.app
    (RawCompletion.originalSupportedNestedPaths_simplex chosen inside sharedNames (@kept) (@partialTrees)
      (@sharedTrees) (@keptRelations) (@keptPartials) fourScalars sourceData fourToTwo
      (SimplexCategory.δ (n := 1) 1)) originalPath

/-- Theorem 7.7 at the internal face: the actual mixed comparison on the two
original marked nonflat changes agrees with restriction along the face that
composes them, retaining the whole comparison in the supported target. -/
theorem actualNonflatNestedPath_internalFace : type_of% actualInternalFaceProof :=
  actualInternalFaceProof

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked
