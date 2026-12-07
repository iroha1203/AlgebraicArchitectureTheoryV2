import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialLedgerSwapModel
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialExecutionRecords

/-! # Read the original nonidentity ledger comparison in Execution -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.OriginalPolynomialExecutionExamples
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open LedgerWholeComparisons PolynomialTotalTerminals

local notation "ledgerSource" => ledgerDiagram (ledgerSplitData (1 : ℤ) 0)
local notation "ledgerTarget" => ledgerDiagram (ledgerSplitData (0 : ℤ) 0)

/-- The split swap is an actual comparison of the two independent original
ledger records. Both original fixed roles are held by the same comparison. -/
def ledgerSwapComparison : WholeDiagramComparison ledgerSource ledgerTarget where
  vertexIso _ := ledgerSwapModelIso
  shared_source e := nomatch e.2.2
  shared_target e := nomatch e.2.2
  fixed _ K _ _ s x := by
    rcases s with ⟨s, hs | hs⟩ <;> subst s <;> rfl
  square e := nomatch e.2.2
  parameter p := nomatch p

/-- The independently chosen native comparison exchanges the two original
split coordinates of the first integral basis vector. -/
theorem ledgerSwapComparison_split_value :
    (ledgerSwapComparison.vertexIso PUnit.unit).hom.app ℤ .split ![1, 0] = ![0, 1] := by
  funext j
  fin_cases j <;> rfl

/-- The actual ledger theory has no relational primitives. -/
private local instance ledgerComparisonRelEmpty :
    IsEmpty ((ledgerSpec ℤ).theory PUnit.unit).signature.Rel :=
  (ledgerSpec ℤ).relationEmpty PUnit.unit

/-- The actual ledger theory has no partial primitives. -/
private local instance ledgerComparisonPartialEmpty :
    IsEmpty ((ledgerSpec ℤ).theory PUnit.unit).signature.Partial :=
  (ledgerSpec ℤ).partialEmpty PUnit.unit

/-- Use the native model category for the original ledger vertex. -/
private local instance ledgerComparisonModelCategory :
    Category (NaturalModels ℤ (equationTheory ledgerEquation)) :=
  @NaturalModels.instCategory ℤ inferInstance (equationTheory ledgerEquation)
    ledgerComparisonRelEmpty ledgerComparisonPartialEmpty

/-- The genuine Execution reader uses the same native comparison at its
original vertex, with the owning identity-theory unit. -/
theorem ledgerSwapExecutionComparison_component :
    let vertex :=
      (CategoryTheory.Quotient.functor (ledgerSpec ℤ).shape.NamedRelation).obj PUnit.unit
    ((originalPolynomialExecutionRecords (ledgerSpec ℤ)).map ledgerSwapComparison).iso.hom.app
        vertex =
      (Pseudofunctor.CoGrothendieck.ι (polynomialTotalSemantics ℤ)
        (diagramPolynomialTheory (ledgerSpec ℤ) PUnit.unit)).map
        (naturalModelCategoryIso ledgerSwapModelIso).hom :=
  (originalPolynomialExecutionComparison_component (ledgerSpec ℤ) ledgerSwapComparison
    ((CategoryTheory.Quotient.functor (ledgerSpec ℤ).shape.NamedRelation).obj PUnit.unit)).trans
      rfl

end SHIGURE.ConstrainedChanges.OriginalPolynomialExecutionExamples
end
