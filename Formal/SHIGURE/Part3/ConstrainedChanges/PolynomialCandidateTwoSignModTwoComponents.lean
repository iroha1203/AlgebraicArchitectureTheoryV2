import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComponentIndex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignModTwoSquare

/-! # The coefficient comparisons at the characteristic-two point

## Implementation notes

Use the nonlinear integral model and the nonfaithful action of
its translation loops. Test the actual index after reduction.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the coefficient test of Theorem 8.6. The unique object supplies the identity arrow
against which the unit and composite components are checked modulo two. -/
private abbrev star : Index := SingleObj.star _
/-- The same nonlinear theory and named data are used in Definition 8.5. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- The original integral object of Definition 8.5 carries the
same named parameter used in the two-chart example. -/
private abbrev item : Σ _ : Index, {A : IndependentMarkedDiagram twoSignSpec integral // A.OriginalRelations} :=
  ⟨star, twoSignDiagram, twoSignRelations⟩

open PrimitiveDiagramCoefficientContextExamples

/-- The test scheme for the nonflat coefficient change in Theorem 8.6. -/
private abbrev special : Over (Spec (.of ℤ)) := Over.mk reduction

/-- The given reduction of the integer model of Definition 8.5. -/
private def modTwo : special ⟶ integral := Over.homMk reduction (Category.comp_id _)

/-- In Theorem 8.6 the unit and the comparison with subsequent
nonflat reduction keep the identity index. The swap from the
same model cannot be substituted, even though it fixes the names. -/
theorem twoSign_modTwo_components :
    letI := independentLawfulGroupoid index integral
    letI := independentLawfulGroupoid index special
    ¬ Flat modTwo.left ∧
      (originalUnitComponent index item).hom.val.index = 𝟙 star ∧
      (originalPairComponent index (𝟙 integral) modTwo item).hom.val.index = 𝟙 star ∧
      (originalPairComponent index (𝟙 integral) modTwo item).hom.val.index ≠ twoSignSwapMatrices.1 := by
  letI := independentLawfulGroupoid index integral
  letI := independentLawfulGroupoid index special
  have h := originalPairComponent_index index (𝟙 integral) modTwo item
  exact ⟨twoSign_modTwo_admits.1, originalUnitComponent_index index item, h,
    fun e => twoSignSwap_nonidentity (e.symm.trans h)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
