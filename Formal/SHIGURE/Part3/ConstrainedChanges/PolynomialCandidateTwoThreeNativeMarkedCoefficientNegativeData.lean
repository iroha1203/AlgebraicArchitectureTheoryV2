import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPullbackComponent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeNativeAllMarks
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExample

/-! # The original bare identity between signed-mark choices and its D(3) pullback

## Implementation notes

The two rows share the original model and generator. They differ at the positive fixed name.
Keeping these two choices in one indexed family lets the actual coefficient operation pull both
the comparison and its named values along the same localization morphism.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

namespace LocalizedFixedPinNegative

attribute [local instance] diagramFixedRelEmpty diagramFixedPartialEmpty

/-- The two indexed rows for Definition 8.5 use the same relation-free fixed signatures when the
positive value changes. -/
local instance markedFixedRelEmpty (b : markedSpec.FixedBlock) :
    IsEmpty (markedSpec.fixedSignature b).emptyTheory.signature.Rel :=
  diagramFixedRelEmpty b

/-- Both rows inherit empty partial signatures from the signed diagram, so the Definition 8.5
substitution uses total operations. -/
local instance markedFixedPartialEmpty (b : markedSpec.FixedBlock) :
    IsEmpty (markedSpec.fixedSignature b).emptyTheory.signature.Partial :=
  diagramFixedPartialEmpty b

/-- The actual D(3) localization over the integral base. -/
abbrev chartBase : Over (Spec (.of ℤ)) := Over.mk three.map

/-- The original coefficient change to the existing D(3) chart. -/
def chartMap : chartBase ⟶ integral := Over.homMk three.map (Category.comp_id _)

/-- Keep the original execution data and assign the negative signed mark to the positive name. -/
def changed : IndependentMarkedDiagram markedSpec integral :=
  { markedDiagram with fixedMark := fun b => by cases b <;> exact markedDiagram.fixedMark .negative }

/-- The one-object original index of the negative example. -/
abbrev Index := Discrete PUnit.{1}

/-- Both rows lie over this same original index object. -/
abbrev star : Index := ⟨PUnit.unit⟩

/-- Both rows use the same original theory and name actions. -/
abbrev index := constantOriginalDiagramIndex markedSpec Index

/-- Read the two original rows before coefficient change. -/
abbrev read (_ : Index) (b : Bool) :
    {A : IndependentMarkedDiagram markedSpec integral // A.OriginalRelations} :=
  match b with
  | false => ⟨markedDiagram, fun r => nomatch r⟩
  | true => ⟨changed, fun r => nomatch r⟩

/-- The comparison starts at the row with the original signed marks. -/
abbrev source : Σ _ : Index, Bool := ⟨star, false⟩

/-- The comparison targets the row with the substituted fixed value. -/
abbrev target : Σ _ : Index, Bool := ⟨star, true⟩

/-- Test diagrams for Definition 8.5. Placing both mark choices over one integral index isolates the
changed fixed identification before pullback to D(3). -/
abbrev originalRows :=
  ofIndependentDiagrams (D := fun _ : Index => markedSpec) (alignment := fun _ => rfl) read

/-- The actual coefficient change of the same indexed marked data. -/
abbrev chartRead := pullbackIndependentData chartMap read

/-- The whole original execution diagrams pulled along D(3). -/
abbrev chartRows :=
  ofIndependentDiagrams (D := fun _ : Index => markedSpec) (alignment := fun _ => rfl) chartRead

/-- The marked rows differ only in their fixed marks, so the original
execution uses the same models and generator maps. -/
theorem sameOriginalExecution :
    originalRows.diagram star false = originalRows.diagram star true :=
  rfl

/-- The bare whole original comparison is identity on the shared execution
and lies over the identity index. -/
def sameWhole : Comparison originalRows index.theory source target :=
  Comparison.ofDiagramEq index.theory originalRows sameOriginalExecution

/-- Apply the genuine whole comparison pullback to the original identity. -/
def chartWhole : Comparison chartRows index.theory source target :=
  pullbackIndependentComparison chartMap read index.theory sameWhole

end LocalizedFixedPinNegative
end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
