import Formal.SHIGURE.Part5.Diagnostics.CellHomology
import Formal.SHIGURE.Part5.Arithmetic.RepairSolution
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# 補題C.4　整数基底付きの複体と修復行列

## Implementation notes

付録 C.5 の有界複体での次数 n の計算には、連続した二つの項の有限整数基底だけを使う。微分の行列を与える証明書は別に置かず、元の微分から作る。
-/

open Matrix CategoryTheory
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))

/-- 補題C.4 の A。前の整数微分を指定基底で表す。 -/
def differential := LinearMap.toMatrix a b (C.d (n-1) n).hom

/-- 補題C.4 の A の成分表示。 -/
theorem differential_apply (j : J) (i : I) :
    differential C n a b j i = b.repr ((C.d (n-1) n).hom (a i)) j :=
  LinearMap.toMatrix_apply _ _ _ _ _

/-- 補題C.4 の A と元の整数微分の可換性。 -/
theorem differential_mulVec (x : C.X (n-1)) :
    differential C n a b *ᵥ a.equivFun x = b.equivFun ((C.d (n-1) n).hom x) :=
  LinearMap.toMatrix_mulVec_repr a b _ x

/-- 補題C.4 の行列上の修復を複体の元に戻す。 -/
theorem differential_solve (x : I → ℤ) (z : C.X n) :
    differential C n a b *ᵥ x = b.equivFun z ↔
      (C.d (n-1) n).hom (a.equivFun.symm x) = z := by
  rw [← b.equivFun.injective.eq_iff, ← differential_mulVec C n a b,
    a.equivFun.apply_symm_apply]

/-- 補題C.4 の整数像を座標で判定する。 -/
theorem range_iff_matrix (z : C.X n) :
    z ∈ LinearMap.range (C.d (n-1) n).hom ↔
      ∃ x, differential C n a b *ᵥ x = b.equivFun z := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,differential_mulVec C n a b x⟩
  · rintro ⟨x,h⟩
    exact ⟨_,(differential_solve C n a b x z).mp h⟩

/-- 定理C.5 で用いる補題C.4 の元の整数類の零判定。 -/
theorem class_zero_iff_matrix (z : LinearMap.ker (C.d n (n+1)).hom) :
    classOf C n z = 0 ↔ ∃ x, differential C n a b *ᵥ x = b.equivFun z.val :=
  (classOf_eq_zero_iff C n z).trans (range_iff_matrix C n a b _)

end SHIGURE.IntegerRegulator
