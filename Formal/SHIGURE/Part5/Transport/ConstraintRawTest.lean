import Formal.SHIGURE.Part5.Transport.ConstraintRaw
import Formal.SHIGURE.Part5.Transport.ConstraintSolutionTest

/-!
# 構成14.10c　許容されない状態の輸送

## Implementation notes

同じ二乗の量と同じパラメータを持つ二つの記録を、係数変更の前に判定する。
不許容の場合にも行列の全成分を二元体へ運べる。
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

/-- 恒等の状態行列を持つ生記録。 -/
def original : Raw problem ℤ := ⟨⟨PUnit.unit⟩,quadraticCandidate.data,quadraticCandidate.unitInverse⟩

/-- 許容部分には恒等状態の記録が入る。 -/
theorem valid_original : valid problem original :=
  ((normal problem ℤ).symm exampleRecord).property

/-- 順方向の状態を倍にしても生記録は定義できる。 -/
def doubled : Raw problem ℤ := ⟨⟨PUnit.unit⟩,badRaw,quadraticCandidate.unitInverse⟩

/-- 倍化した状態は二乗の量を保存せず、許容条件を破る。 -/
theorem invalid_doubled : ¬ valid problem doubled := by
  intro h
  let c : IndexedDiagramCandidate problem.spec ℤ := normal problem ℤ ⟨doubled,h⟩
  exact badRaw_not_candidate ⟨c.2,rfl⟩

/-- 不許容の記録も、順方向と逆方向の全行列成分が移る。 -/
theorem doubled_mod_two (e : quadraticSpec.shape.Edge) :
    (rawMap problem reduce doubled).data.matrices e =
      (badRaw.matrices e).map reduce.toRingHom := rfl

end Test
end SHIGURE.Transport.Constraint
