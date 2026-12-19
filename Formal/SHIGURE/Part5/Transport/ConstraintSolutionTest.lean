import Formal.SHIGURE.Part5.Transport.ConstraintSolutions
import Formal.SHIGURE.Part5.Transport.ConstraintValueTest
import Mathlib.Data.ZMod.Basic

/-!
# 構成14.10c　二乗図式の解と係数変更

## Implementation notes

逆行列を含む実際の図式で、固定した端点の恒等同定を用いる。
係数の輸送には整数環から二元体への標準の準同型を用いる。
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


open PolynomialTotalTerminals

/-- 保持パラメータと両向きの状態行列をすべて含む記録。 -/
def exampleRecord : Record problem ℤ :=
  (⟨⟨PUnit.unit⟩, quadraticCandidate⟩ : IndexedDiagramCandidate problem.spec ℤ)

/-- 組立条件を再検査した図式。 -/
def candidate : Admitted problem ℤ := ⟨exampleRecord,checked problem exampleRecord⟩

/-- 逆行列の組の順方向の辺から選んだ固定端。 -/
def anchor (p : EndpointChoice) : ModelGroupoid (TotalCategory (polynomialTotalSemantics ℤ)) :=
  (meaning problem ℤ homEdge ⋙ p.functor _).obj candidate

/-- 保持パラメータとその二乗の組は指定値になる。 -/
theorem measured : evaluate testRead.output (read problem input exampleRecord) = ![(1 : ℤ),1] := by
  funext i
  fin_cases i <;> simp [evaluate, testRead, parameter_eq]

/-- 始域と終域のいずれでも指定条件を満たす解。 -/
def witness (p : EndpointChoice) : Sol problem homEdge testRead p (anchor p) condition :=
  conditionalFiberObj _ _ _ _ candidate (Iso.refl _) ⟨_,accepted⟩ measured

/-- 非単射な係数変更。 -/
def reduce : ℤ →ₐ[ℤ] ZMod 2 := Algebra.ofId ℤ _

/-- 係数変更後に解に残る評価値。 -/
theorem reduced_value (p : EndpointChoice) :
    ((solutions problem homEdge testRead p (anchor p) condition reduce).obj
      (witness p)).snd.as.val = values reduce.toRingHom ![(1 : ℤ),1] :=
  (solutions_obj problem homEdge testRead p (anchor p) condition reduce (witness p)).2.2

end Test

end SHIGURE.Transport.Constraint
