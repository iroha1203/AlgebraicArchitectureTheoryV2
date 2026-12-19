import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialBounds
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialSquare
import Formal.SHIGURE.Part5.Transport.ProtocolBaseLoop

/-!
# 構成14.10b　二乗ループの印付き記録

## Implementation notes

原始操作を二乗、観測を零とし、状態写像には負の恒等を指定する。
全テストでの線形性を満たす生記録でも、生成辺の可換性が独立に破れる。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}

namespace Test
open SheafPolynomialQuadraticExamples Change.Loop SHIGURE.Transport.Execution.Swap
open SymmetricSheafDegreeExamples

/-- 状態と同じ直線への零観測。 -/
def readZero : axis ⟶ axis := zeroNaturalMap line line

/-- 二乗は零観測を保つ。 -/
theorem observed : power ≫ readZero = readZero := rfl

/-- 負の恒等は零観測を保つ。 -/
theorem over : minus ≫ readZero = readZero := rfl

/-- 二乗は負の恒等と可換でない。 -/
theorem different : power ≫ minus ≠ minus ≫ power := by
  intro h
  apply not_odd
  intro T g x
  have e := congrArg (fun a : axis ⟶ axis => a.app T g x) h.symm
  change square.app T g (minus.app T g x) = minus.app T g (square.app T g x) at e
  rwa [minus_app,minus_app] at e

/-- 生成辺と観測の次数を指定する。 -/
def bound (d : ℕ) : Bounds (Quiver.SingleObj Unit) := ⟨fun _ => d,fun _ => 0⟩

/-- 第7章の二乗ループの一段階。 -/
def trial (m : axis ⟶ axis) : Step (obs axis) (Carrier.points (𝟙 base)) :=
  record power readZero m (Carrier.points (𝟙 base)) (0 : ModulePoint line (𝟙 base)) observed

/-- 原始操作ごとの次数の検査に成功する。 -/
theorem fits : Within (bound 2) (trial minus).src := by
  constructor
  · intro a b i
    change degree ((action power).map ((Paths.of (Quiver.SingleObj Unit)).map i)) 2
    rw [edge]
    exact two
  · exact fun _ => zero_hasDegreeLE_zero line line

/-- 同じ図式を一次以下としては使えない。 -/
theorem fails : ¬ Within (bound 1) (trial minus).src := by
  intro h
  have c := h.edge (Quiver.SingleObj.toHom ())
  change degree ((action power).map loop) 1 at c
  rw [show (action power).map loop = power from edge power _] at c
  exact not_one c

/-- 負の恒等は状態写像として型が合う。 -/
theorem typed : Typed (bound 2) (trial minus) := ⟨fits,fits,fun _ => minus_linear⟩

/-- 操作と同じ二乗を状態写像に使うと型が合わない。 -/
theorem untyped : ¬ Typed (bound 2) (trial power) :=
  fun h => not_linear (h.state ((paths inclusion).obj vertex))

/-- 生の型は正しくても、ループを除いて初めて許容される。 -/
theorem loses_edge :
    ¬ (trial minus).Valid ∧ ((trial minus).keep inclusion).Valid :=
  loses power readZero minus _ _ observed over different

end Test

end SHIGURE.Transport.Execution.Marked.Poly
