import Mathlib.CategoryTheory.SingleObj
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEvaluatedMarkedHom
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeArrayLocus

/-! # A nonidentity translation survives the two-chart evaluation

## Implementation notes

A constant indexed theory permits two different translations with the
same underlying marked diagram comparison. Theorem 8.6 must retain
both, even on an object with its two fixed names and a nonzero column.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals
open AtlasExample (charts)

/-- A single theory can have nontrivial translation loops in Definition 8.5. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- The unique object of the translation groupoid in this test of Theorem 8.6. -/
private abbrev star : Index := SingleObj.star _
/-- The constant action of Definition 8.5 keeps all original names. -/
private abbrev index := constantOriginalDiagramIndex ordinaryUnitSpec Index
/-- The lawful integral objects for the comparison test of Theorem 8.6. -/
private abbrev dataAt (_ : Index) :=
  {A : IndependentMarkedDiagram ordinaryUnitSpec integral // A.OriginalRelations}
/-- Read the independent objects of Definition 8.5 without choosing a candidate. -/
private abbrev read (i : Index) : dataAt i → dataAt i := id
/-- Use the original quotient actions of Definition 8.5 for the comparison. -/
private abbrev rows := ofIndependentDiagrams (alignment := fun _ : Index => rfl) read
/-- The independently specified integral object of Definition 8.5. -/
private abbrev source : Σ i, dataAt i :=
  ⟨star, originalOrdinaryUnitDiagram, ordinaryUnit_relations⟩
/-- A nonidentity loop for testing the translation requirement of Theorem 8.6. -/
private abbrev swap : star ⟶ star := Equiv.swap false true
local notation "G" => independentMarkedGroupoid index read

/-- The constant action in Definition 8.5 permits a swap over the identity diagram comparison. -/
private def permuted :
    letI := G
    source ⟶ source := by
  letI := G
  let original := Comparison.refl (N := rows) (T := index.theory) source
  exact ⟨⟨swap, original.whole, original.vertex_base⟩,
    PreservesNamedPins.refl (N := rows) (T := index.theory)
      (marks := independentNamedPins index read) source⟩

/-- Theorem 8.6 on the integral model with the two original charts. -/
private abbrev recovery :=
  evaluatedMarkedHomEquiv index star originalOrdinaryUnitDiagram ordinaryUnit_relations charts ordinaryUnitCharts
    star originalOrdinaryUnitDiagram ordinaryUnit_relations charts ordinaryUnitCharts

/-- This test of Theorem 8.6 with the constant action of Definition 8.5
recovers the original permutation after evaluating on D(2) and D(3). -/
theorem evaluated_swap_recovers :
    letI := G
    recovery.val.symm (recovery.val permuted) = permuted :=
  recovery.val.symm_apply_apply _

/-- The index cannot be replaced by the identity in Theorem 8.6,
even though the permutation fixes every original named column. -/
theorem evaluated_swap_nonidentity :
    letI := G
    (recovery.val permuted).val.index ≠ 𝟙 star := by
  letI := G
  intro h
  have e : swap = 𝟙 star := (recovery.property permuted).symm.trans h
  have value := congrArg (fun f : star ⟶ star => (show Equiv.Perm Bool from f) false) e
  change true = false at value
  cases value

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
