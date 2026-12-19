import Formal.SHIGURE.Part5.Transport.ConstraintCoordinates
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminals
import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonMatrixExamples

/-!
# 構成14.10c　翻訳比較で値が変わる原始式

## Implementation notes

第8章の sort の交換と符号変更を持つ比較を用いる。
翻訳に応じて異なる定数を選ぶだけでも、比較不変性が失われる。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]

namespace Test
open PolynomialIndexedMixedFixture PolynomialIndexedMixedIndex PolynomialIndexedMixedNativeExample
open PolynomialIndexedMixedWordExample

/-- 第8章の二つの翻訳とその間の同型。 -/
def mixed : Input ℤ where
  Index := Bool
  groupoid := twoIndexGroupoid
  spec := spec
  shape := shape
  same _ := rfl
  original := originalIndex

/-- 正負二つの意味図式から抽出した全係数。 -/
def signs (i : Bool) : Record mixed ℤ :=
  indexedSemanticCandidate (R := ℤ) spec ⟨i, diagram i⟩

/-- 頂点の行列を含む実際の翻訳比較。 -/
def signArrow : signs false ⟶ signs true := by
  letI := twoIndexGroupoid
  letI := indexedSemanticGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex
  letI := indexedCandidateGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex
  exact (indexedSemanticExtraction (R := ℤ) spec shape (fun _ => rfl) originalIndex).map
    mixedNativeComparison

/-- 翻訳添字により定数項を変える原始式。 -/
def varying : Inputs mixed 1
  | false, _ => 0
  | true, _ => 1

/-- 固定原始式の条件を外すと同型な記録上で評価が異なる。 -/
theorem varying_not_fixed (o : Observation mixed 1 1) : o.coordinates ≠ varying := by
  intro h
  have e := o.fixed signArrow 0
  rw [h] at e
  change MvPolynomial.aeval (diagram false).toCandidate.data.coordinates
    (0 : MvPolynomial (spec false).Coordinate ℤ) =
    MvPolynomial.aeval (diagram true).toCandidate.data.coordinates
    (1 : MvPolynomial (spec true).Coordinate ℤ) at e
  rw [map_zero, map_one] at e
  exact zero_ne_one e

end Test
end SHIGURE.Transport.Constraint
