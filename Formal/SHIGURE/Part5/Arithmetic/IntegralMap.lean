import Formal.SHIGURE.Part5.Arithmetic.IntegralLattice
import Formal.SHIGURE.Part5.Arithmetic.BasedHarmonic
import Formal.SHIGURE.Part5.Arithmetic.LatticeIntersection

/-!
# 定理C.7　整数微分の像と実微分

## Implementation notes

複体の次数を独立にしておけば、次数の平行移動を行っても整数格子と実微分を同じ式で比較できる。実係数変更と整数座標の可換性で像の離散性を元の整数格子に帰着する。
-/

open Module TensorProduct
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (m n : ℤ)
    (i : (changeRing C ℝ).X m ≃ₗ[ℝ] U) (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)

/-- 定理C.7 で選んだ内積の座標に移した実微分。 -/
abbrev realD : U →ₗ[ℝ] V :=
  Hodge.differential ((changeRing C ℝ).d m n) i j

/-- 定理C.7 の実微分が整数元に及ぼす作用。 -/
theorem real_d_embed (x : C.X m) :
    realD C m n i j (embed C m i x) = embed C n j ((C.d m n).hom x) := by
  rw [embed_apply, embed_apply, realD, Hodge.differential_apply]
  exact congrArg j (changeRing_d_tmul C ℝ m n 1 x)

/-- 定理C.7。実微分の下での整数格子の像は元の整数微分像の埋め込み。 -/
theorem map_integralLattice :
    (integralLattice C m i).map ((realD C m n i j).restrictScalars ℤ) =
      (LinearMap.range (C.d m n).hom).map (embed C n j) := by
  rw [integralLattice, ← LinearMap.range_comp, ← LinearMap.range_comp]
  exact congrArg LinearMap.range (LinearMap.ext (real_d_embed C m n i j))

/-- 定理C.7 の整数微分像は次の次数の整数格子に含まれる。 -/
theorem map_integralLattice_le :
    (integralLattice C m i).map ((realD C m n i j).restrictScalars ℤ) ≤ integralLattice C n j := by
  rw [map_integralLattice, ← LinearMap.range_comp]
  exact LinearMap.range_comp_le_range _ _

/-- 定理C.7 の整数微分像の離散性。終域の整数格子の離散性は整数基底から従う。 -/
theorem discrete_map_integralLattice [DiscreteTopology (integralLattice C n j)] :
    DiscreteTopology ((integralLattice C m i).map ((realD C m n i j).restrictScalars ℤ)) :=
  discrete_of_le (map_integralLattice_le C m n i j)

end SHIGURE.IntegerRegulator
