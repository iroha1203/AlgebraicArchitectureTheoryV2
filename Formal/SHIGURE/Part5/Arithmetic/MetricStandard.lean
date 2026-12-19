import Formal.SHIGURE.Part5.Arithmetic.Metric
import Formal.SHIGURE.Part5.Arithmetic.IntegralStandard

/-!
# 定理C.7　指定整数基底の標準内積

## Implementation notes

有限自由な整数項の基底を指定するだけで、標準内積の選択を構成できる。一般の内積も同じ型で指定できるように、標準内積は構成の一つとして与える。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice
namespace Metric
variable {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (n : ℤ)

variable (C) (I : ℤ → Type v) [∀ n, Fintype (I n)] (b : ∀ n, Basis (I n) ℤ (C.X n))

/-- 定理C.7 の標準内積。指定整数基底での係数を EuclideanSpace の座標にする。 -/
def standard : Metric C where
  Index := I
  basis := b
  Space n := EuclideanSpace ℝ (I n)
  coord n := ((b n).baseChange ℝ).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm

/-- 定理C.7 で標準内積を指定した整数基底は実正規直交基底になる。 -/
theorem standard_orthonormal :
    Orthonormal ℝ (fun l => embed C n ((standard C I b).coord n) (b n l)) := by
  classical
  have h : (fun l => embed C n ((standard C I b).coord n) (b n l)) =
      ⇑(EuclideanSpace.basisFun (I n) ℝ) := by
    funext l
    apply (WithLp.linearEquiv 2 ℝ (I n → ℝ)).injective
    change ((b n).baseChange ℝ).equivFun ((1 : ℝ) ⊗ₜ[ℤ] b n l) = _
    funext r
    rw [← Basis.baseChange_apply, Basis.equivFun_self]
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  rw [h]
  exact (EuclideanSpace.basisFun (I n) ℝ).orthonormal

/-- 定理C.7 で標準内積のとき各項の格子体積は 1。 -/
theorem standard_volume :
    volume ((standard C I b).lattice n) = 1 :=
  volume_integralLattice_eq_one C n _ (b n) (standard_orthonormal C n I b)

end Metric

end SHIGURE.IntegerRegulator
