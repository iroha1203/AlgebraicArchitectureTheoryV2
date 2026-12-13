import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientRecordedEntryUnique
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedInverseEntry
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignModTwoSquare

/-! # Matrix and inverse readouts at the characteristic-two point

## Implementation notes

The chosen map kills the integer two. Check the actual pullback
on each original comparison chart and each new inverse entry.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the entry test of Theorem 8.6. A loop at the sole object gives paired matrix and
inverse entries to inspect after reduction modulo two. -/
private abbrev star : Index := SingleObj.star _
/-- The same nonlinear theory and named data are used in Definition 8.5. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- The positive locus of Definition 8.5 is imposed on both charts. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- Use the actual D(2) and D(3) arrays from Theorem 8.6. -/
private abbrev item : Σ i, RecordedCandidate decl i := ⟨star, twoSignRecorded⟩

open PrimitiveDiagramCoefficientContextExamples

/-- The test scheme for the nonflat coefficient change in Theorem 8.6. -/
private abbrev special : Over (Spec (.of ℤ)) := Over.mk reduction

/-- The given reduction of the integer model of Definition 8.5. -/
private def modTwo : special ⟶ integral := Over.homMk reduction (Category.comp_id _)

open IndependentMarkedDiagram PolynomialCandidateNativePins CategoryTheory.Limits

/-- In Theorem 8.6 the nonflat integer example retains the inverse
variable on every member of the re-extracted affine cover. -/
theorem twoSign_modTwo_inverse (j : (actualAffineTestCover item.2.1.U modTwo.left).I₀)
    (l : twoSignSpec.UnitName) :
    recordedInverse (fun i => (decl i).pullback modTwo) star
        (coefficientRecordedObject modTwo decl star item.2) j l =
      chartEntryMap (actualAffineTestCover_chartMap item.2.1.U modTwo.left j)
        (recordedInverse decl star item.2 (actualAffineTestCover_chartIndex item.2.1.U modTwo.left j) l) :=
  coefficientRecordedObject_inverse modTwo decl star item.2 j l

/-- Test the actual nonidentity translation of Definition 8.5 over
the fiber product with the characteristic-two point of Theorem 8.6. -/
theorem twoSign_modTwo_matrix (z : twoSignSpec.shape.Vertex)
    (r : (item.2.1.comparisonCover item.2.1).I₀) (s : (twoSignSpec.signature z).SortType) :
    let p := (item.2.1.comparisonCover item.2.1).f r
    let q := pullback.snd modTwo.left p
    let g := pullback.fst modTwo.left p
    let h : g ≫ modTwo.left = q ≫ p := pullback.condition
    let L := Marked.freeModuleSheaf (pullback modTwo.left p) (twoSignSpec.rank z s)
    let d := fun i => (decl i).pullback modTwo
    let y := coefficientRecordedFamily modTwo decl item
    let b := coefficientRecordedArrow index modTwo decl item item twoSignSwapMatrices
    b.1 ≠ 𝟙 star ∧
      map L ((nativePolynomialPullback g).map (recordedVertexMap index d z y y b))
          (coefficientFrame index modTwo decl z item p q g h (recordedSource index decl item item z r s)) =
        frameAction (coefficientFrame index modTwo decl z item p q g h
          (recordedTarget index decl item item twoSignSwapMatrices z r s))
          (Matrix.GeneralLinearGroup.map q.appTop.hom
            (recordedEntry index decl item item twoSignSwapMatrices z r s)) := by
  intro p q g h L d y b
  exact ⟨twoSign_modTwo_square.1, coefficientRecordedEntry_action index modTwo decl
    item item twoSignSwapMatrices z r s q g h⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
