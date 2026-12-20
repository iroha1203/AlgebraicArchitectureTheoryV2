import Formal.SHIGURE.Part5.Geometry.LineLaw
import Formal.SHIGURE.Part5.Geometry.RootDual

/-!
# 定理D.3　双対数環上の同じ原始 Law の正負例

## Implementation notes

例6.8 と同じ二乗零の関係式を原始表示から作る。双対数環上の二つの係数を
構成6.4 の実データに代入し、全係数拡大での Law を直接比較する。
-/

open SHIGURE.TensorRealization SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Marked MvPolynomial
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Line

open SHIGURE.FiniteRoot

variable (k : Type u) [CommRing k]

/-- 定理D.3 の変数一つの二乗零の関係式。 -/
abbrev square : MvPolynomial (Fin 1) k := X 0 ^ 2

/-- 定理D.3 の二乗零の関係式を実際のアフィン実現の担体で検査する。 -/
theorem square_iff (x : Dual k) :
    (law (square k)).Holds (algebraMap k (Dual k))
      (dataOfAssignment k (chart 1) (fun _ => x)).realization ↔ x ^ 2 = 0 := by
  rw [holds_iff _ _ (dataOfAssignment k (chart 1) (fun _ => x)).carrierBasis,
    square, map_pow, aeval_X, scalar_assignment]

/-- 定理D.3 の実現。補題D.1 の双対数の生成元は二乗零を満たす。 -/
theorem holds_epsilon :
    (law (square k)).Holds (algebraMap k (Dual k))
      (dataOfAssignment k (chart 1) (fun _ => epsilon k)).realization :=
  (square_iff k _).mpr (epsilon_sq k)

/-- 定理D.3 の非実現。単位元と零を区別するため係数環を非自明とする。 -/
theorem not_holds_one [Nontrivial k] :
    ¬ (law (square k)).Holds (algebraMap k (Dual k))
      (dataOfAssignment k (chart 1) (fun _ => (1 : Dual k))).realization := by
  letI : Nontrivial (Dual k) := ⟨⟨_, _, epsilon_ne_zero k⟩⟩
  rw [square_iff, one_pow]
  exact one_ne_zero

end SHIGURE.Diagnostic.Line
