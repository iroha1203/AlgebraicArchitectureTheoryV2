import Formal.SHIGURE.Part5.Transport.ConstraintTensorRawTrees
import Formal.SHIGURE.Part5.Transport.RestrictionProper

/-!
# 構成14.10c　観測を取り除く二頂点での制限

## Implementation notes

禁止座標を保持する方法では消せない観測を除き、未検査の全記録と組立途中の全型について整数から二元体への係数変更と照合する。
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
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open PolynomialIndexedNativeComparisons
namespace Tensor
variable [Algebra k R] [Algebra k S] [Algebra k U]
open RichProperWholeFixture PolynomialIndexedProperContextExample
open Restriction.Example (proper)
namespace Example

/-- 一入力の観測で定数項に対応する実際の座標。 -/
def observationSlot :
    BoundedPrimitiveCoefficientIndex (finiteSpec.rank false) (finiteSpec.degree false) :=
  .inl ⟨ActualModelExamples.Total.observe, (0 : Fin 1), ⟨0, by simp⟩⟩

/-- 観測の定数項は一入力の多重線形性に反する。 -/
theorem observation_forbidden : ¬ Allowed observationSlot := by
  intro h
  have a := h ⟨ActualModelExamples.SortName.state, .here⟩
  change ∑ _ : Fin 1, (0 : ℕ) = 1 at a
  simp at a

/-- 削除した観測の禁止座標を追加したままでは支持を確保できない。 -/
theorem equation_omitted :
    ∃ i, ¬ (↑((spec finiteSpec).extraEquation i).vars : Set (spec finiteSpec).Coordinate) ⊆
      retainedDiagramCoordinates finiteSpec properU := by
  refine ⟨.inr ⟨false,observationSlot,observation_forbidden⟩,fun h =>
    omittedObservationCoordinate_not_retained (h ?_)⟩
  change omittedObservationCoordinate ∈
    (MvPolynomial.X omittedObservationCoordinate : MvPolynomial finiteSpec.Coordinate ℤ).vars
  simp

/-- 同じ観測を外して、未検査の記録と中間値の全ての型で係数を二元体に移せる。 -/
theorem omission_square (t : IndexedDiagramRuleType (input (single finiteSpec)).spec)
    (x : (rawData (input (single finiteSpec)) ℤ).Data t) :
    rawDataSelect proper t ((rawChange (input (single finiteSpec)) properReduction).onData t x) =
      (rawChange (input (Restriction.smaller proper)) properReduction).onData
        (typeSelect proper t) (rawDataSelect proper t x) :=
  rawData_square proper properReduction t x

end Example


end Tensor
end SHIGURE.Transport.Constraint
