import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionFixtureFamily

/-! # The actual retained copying state on every scheme test -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open AlgebraicGeometry CategoryTheory Opposite SemanticChanges DeclarationContext

/-- The same original state name in the retained declaration context. -/
abbrev retainedStateSort := CopyingBooleanRelationContext.stateName

/-- The smaller declaration context keeps this very same state sort. -/
def restrictedStateSort :
    (Selected.theory CopyingBooleanRelationContext.stateOnly).signature.SortType :=
  ⟨(), Set.mem_singleton _⟩

/-- Specialize the supported inclusion of Construction 7.5 at the sole theory to read the same state
after taking the reduct. -/
private abbrev stateContextInclusion :=
  CopyingSchemeCompletionFixture.restricted_le_retained (Discrete.mk ())

/-- The actual copied model on the current coefficient scheme. -/
def retainedCopiedModel {S : Scheme} (f : S ⟶ CopyingPrimitiveExamples.base) :=
  (Copying.restrictCopyingCoefficients CopyingBooleanRelationContext.oldTheory f).obj copyingModel

/-- The actual native declaration reduct on that same coefficient scheme. -/
def restrictedCopiedModel {S : Scheme} (f : S ⟶ CopyingPrimitiveExamples.base) :=
  (Copying.restrictCopyingPresentation stateContextInclusion S).obj (retainedCopiedModel f)

/-- Read the declared state sheaf in the identity test of the actual source model. -/
abbrev RetainedStateSections {S : Scheme} (f : S ⟶ CopyingPrimitiveExamples.base) :=
  ((retainedCopiedModel f).obj.carrier retainedStateSort).val.obj (op (Over.mk (𝟙 S)))

/-- Read the retained state sheaf in the identity test of the actual context reduct. -/
abbrev RestrictedStateSections {S : Scheme} (f : S ⟶ CopyingPrimitiveExamples.base) :=
  ((restrictedCopiedModel f).obj.carrier restrictedStateSort).val.obj (op (Over.mk (𝟙 S)))

/-- Coefficient transport provides an actual section in the source state
sheaf through the same relative test pulled to the original scheme. -/
theorem retainedStateSection {S : Scheme} (f : S ⟶ CopyingPrimitiveExamples.base) :
    Nonempty (RetainedStateSections f) := by
  let pulledTest := (Over.map f).obj (Over.mk (𝟙 S))
  exact ⟨(Copying.constantSections CopyingBooleanRelationContext.nativeModel.obj pulledTest).onSort
    retainedStateSort false⟩

/-- The proper reduct keeps the original state section in the same test. -/
theorem restrictedStateSection {S : Scheme} (f : S ⟶ CopyingPrimitiveExamples.base) :
    Nonempty (RestrictedStateSections f) :=
  retainedStateSection f

/-- Evaluate the actual source state sheaf at the current coefficient test. -/
def retainedStateValue (S : Coefficients) : Bool :=
  @decide (Nonempty (RetainedStateSections S.hom.unop)) (Classical.propDecidable _)

/-- Independently evaluate the actual proper reduct at that coefficient test. -/
def restrictedStateValue (S : Coefficients) : Bool :=
  @decide (Nonempty (RestrictedStateSections S.hom.unop)) (Classical.propDecidable _)

/-- The actual source state sheaf has a section in every test. -/
theorem retainedStateValue_true (S : Coefficients) : retainedStateValue S = true :=
  @decide_eq_true _ (Classical.propDecidable _) (retainedStateSection S.hom.unop)

/-- The actual proper reduct retains a section in every test. -/
theorem restrictedStateValue_true (S : Coefficients) : restrictedStateValue S = true :=
  @decide_eq_true _ (Classical.propDecidable _) (restrictedStateSection S.hom.unop)

/-- The retained observation commutes with the two actual native tests,
including the nonflat reduction and proper context. -/
theorem retainedStateValue_reduction :
    retainedStateValue anchor.base = restrictedStateValue reductionTest :=
  (retainedStateValue_true _).trans (restrictedStateValue_true _).symm

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
