import Formal.SHIGURE.Part5.Transport.ConstraintTest
import Formal.SHIGURE.Part5.Transport.ConstraintCoordinates

/-!
# 構成14.10c　固定したパラメータの読み取りと単元条件

## Implementation notes

第8章の追加方程式で1に固定されたパラメータを読み、それと二乗を出力する。
第一成分が零、あるいは第二成分だけが不一致となる二つの失敗を区別する。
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


/-- 二乗図式で保持されたパラメータの唯一の成分。 -/
def parameter : quadraticSpec.Coordinate := .inr (.inr ⟨(), (0 : Fin 1)⟩)

/-- 二乗図式の全ての翻訳で共通の原始読み取り。 -/
def input : Inputs problem 1 := fun _ _ => X parameter

/-- 元の方程式により保持パラメータは1に固定される。 -/
theorem parameter_eq {A : Type} [CommRing A] [Algebra ℤ A]
    (x : Record problem A) (j : Fin 1) : read problem input x j = 1 := by
  let z : IndexedDiagramCandidate problem.spec A := x
  let c : CandidateDiagram quadraticSpec A := z.2
  have h := c.equations ()
  have hp : quadraticSpec.extraEquation () =
      (X parameter : MvPolynomial quadraticSpec.Coordinate ℤ) - 1 := rfl
  rw [hp] at h
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h

/-- 全比較に対して不変な原始読み取りと二乗。 -/
def testRead : Observation problem 1 2 where
  coordinates := input
  fixed {_A} _ _ {x y} _ j := (parameter_eq x j).trans (parameter_eq y j).symm
  output := ![X 0, X 0 ^ 2]

/-- 第一成分を単元、第二成分をその二乗に指定する。 -/
def condition : Region ℤ 2 := ⟨{X 1 - X 0 ^ 2},{X 0}⟩

/-- 単元条件と等式を同時に満たす。 -/
theorem accepted : ![(1 : ℤ),1] ∈ condition.locus ℤ := by
  constructor
  · rintro _ rfl
    simp
  · rintro _ rfl
    simp

/-- 等式だけを満たしても単元条件が成立しない。 -/
theorem nonunit : ![(0 : ℤ),0] ∉ condition.locus ℤ := by
  intro h
  have hu := h.2 (X 0) rfl
  simp at hu

/-- 第一成分が単元でも等式に失敗する。 -/
theorem unequal : ![(1 : ℤ),0] ∉ condition.locus ℤ := by
  intro h
  have hz := h.1 (X 1 - X 0 ^ 2) rfl
  simp at hz

end Test

end SHIGURE.Transport.Constraint
