import Formal.SHIGURE.Part5.Transport.ConstraintEntries
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramNormalFormExamples

/-!
# 構成14.10c　二乗と逆行列を含む実際の組立

## Implementation notes

第8章の同じ候補から行列だけを変え、環射を適用する前の適用域で識別する。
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

/-- 固定翻訳は一対象の離散亜群に載せる。 -/
def single (P : PolynomialDiagramSpec k) : Input k where
  Index := Discrete PUnit.{u+1}
  spec _ := P
  shape := P.shape
  same _ := rfl
  original := PolynomialSupportedTerminals.constantOriginalDiagramIndex P _

namespace Test
open GeneralQuadraticExamples WholeDiagramNormalFormExamples

/-- 二乗の量と逆行列を持つ第8章の例。 -/
def problem : Input ℤ := single quadraticSpec

/-- 候補の全ての入力は実際の組立条件を満たす。 -/
theorem good : DiagramAssemblyDefined (problem.spec ⟨PUnit.unit⟩)
    (diagramQuoteInputs quadraticSpec quadraticCandidate) := quadratic_assembly_defined

/-- 状態を倍にすると同じ条件に失敗する。 -/
theorem bad : ¬ DiagramAssemblyDefined (problem.spec ⟨PUnit.unit⟩)
    quadraticBadAssemblyInputs := quadratic_bad_assembly_not_defined

/-- 二乗と逆行列の組立と係数変更を二経路で実行する。 -/
theorem transport {S : Type} [CommRing S] [Algebra ℤ S] (b : ℤ →ₐ[ℤ] S) :
    assemble problem b ⟨PUnit.unit⟩ _ good =
      (change problem b).onData none (⟨⟨PUnit.unit⟩,
        diagramAssemblyCandidate _ _ good⟩ : IndexedDiagramCandidate problem.spec ℤ) :=
  assemble_eq problem b _ _ good

end Test

end SHIGURE.Transport.Constraint
