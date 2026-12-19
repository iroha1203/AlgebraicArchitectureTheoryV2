import Formal.SHIGURE.Part5.Transport.RestrictionCandidate
import Formal.SHIGURE.Part5.Transport.ConstraintTest
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminalExamples

/-!
# 構成14.10c　観測を除く実際の宣言制限

## Implementation notes

第8章の同じ二頂点の図式で、一つのパラメータ座標を保ち、観測の定数項を除く。
この制限を二元体への係数変更と組み合わせる。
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
namespace Restriction
variable [Algebra k R] [Algebra k S] [Algebra k U]

open RichProperWholeFixture PolynomialIndexedProperContextExample
namespace Example

/-- 第8章の実行経路の導出と固定宣言を保った制限。 -/
def proper : Plan (single finiteSpec) :=
  ⟨fun _ => ⟨properU,pathTrees,proper_closed,fixedSorts,fixedTotals,fixedQuantities,
    extraSupport,unitSupport⟩,properOriginalContextInput⟩

/-- 制限前の二頂点図式を正規形で読む。 -/
def record : Record (single finiteSpec) ℤ :=
  (⟨⟨PUnit.unit⟩,RichProperWholeFixture.diagram.toCandidate⟩ :
    IndexedDiagramCandidate (single finiteSpec).spec ℤ)

/-- 同じ制限はパラメータを保つ。 -/
theorem retained : parameterCoordinate ∈
    retainedDiagramCoordinates finiteSpec (proper.atIndex record.1).names :=
  parameterCoordinate_retained

/-- 同じ制限で観測は失われる。 -/
theorem omitted : omittedObservationCoordinate ∉
    retainedDiagramCoordinates finiteSpec (proper.atIndex record.1).names :=
  omittedObservationCoordinate_not_retained

/-- 非平坦な係数変更と真の制限を実際の候補に適用する。 -/
theorem reduced :
    (select proper (ZMod 2)).obj ((send (single finiteSpec) properReduction).obj record) =
      (send (smaller proper) properReduction).obj ((select proper ℤ).obj record) :=
  select_change proper properReduction record

/-- 正規形の比較射でも両経路を結ぶ同型が得られる。 -/
def component :
    (select proper (ZMod 2)).obj ((send (single finiteSpec) properReduction).obj record) ≅
      (send (smaller proper) properReduction).obj ((select proper ℤ).obj record) :=
  (compare proper properReduction).app record

end Example

end Restriction
end SHIGURE.Transport.Constraint
