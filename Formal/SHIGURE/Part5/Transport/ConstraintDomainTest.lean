import Formal.SHIGURE.Part5.Transport.ConstraintDomains
import Formal.SHIGURE.Part5.Transport.ConstraintTest

/-!
# 構成14.10c　二乗の原始式による許容条件の検査

## Implementation notes

第7章の同じ加群の原始式と同じ Law に二つの次数指定を適用する。
組立済みの出力を使う前に、頂点の条件だけを独立に検査する。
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
open GeneralQuadraticExamples ActualModelExamples BoundedPrimitiveBasicExamples
open MvPolynomial


/-- 二乗のモデルで原始式の次数と Law の残差を満たす。 -/
theorem valid_vertex : vertex quadraticSpec () natural.coefficients := by
  refine ⟨natural_hasQuadraticBounds,?_⟩
  have h := (equationTheory_holds_all_iff_coeff_zero validEquations natural).1 model.property
  simpa only [NaturalStructure.toNatural_coefficients] using h

/-- 全ての原始式を一次以下に限った同じ図式の表示。
追加条件は従来の保持パラメータで指定する。 -/
def linearSpec : PolynomialDiagramSpec ℤ := { quadraticSpec with
  degree _ := linearBounds
  extraEquation _ := X (.inr (.inr ⟨(), (0 : Fin 1)⟩)) - 1
  unitValue _ := X (.inr (.inr ⟨(), (0 : Fin 1)⟩)) }

/-- 二乗はこの頂点では次数の検査に失敗する。 -/
theorem invalid_vertex : ¬ vertex linearSpec () natural.coefficients :=
  fun h => natural_not_hasLinearBounds h.1

end Test

end SHIGURE.Transport.Constraint
