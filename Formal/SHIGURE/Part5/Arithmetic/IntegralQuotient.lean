import Formal.SHIGURE.Part5.Arithmetic.IntegralClass
import Formal.SHIGURE.Part5.Arithmetic.LatticeQuotient

/-!
# 定理C.7　飽和した微分像の指数

## Implementation notes

同じ次数の飽和微分像を元の微分像で割り、その代表を整数複体のコホモロジーへ送る。体積比較で使う指数を商同型から得るため、群の位数の等式よりも強い同定が残る。
-/

open CategoryTheory Module
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {U V W : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    {I J : Type*} [Fintype I] [Fintype J]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (i : (changeRing C ℝ).X (n-1) ≃ₗ[ℝ] U)
    (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)
    (k : (changeRing C ℝ).X (n+1) ≃ₗ[ℝ] W)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))
    {K : Type*} (c : Basis K ℤ (C.X (n+1)))

/-- 定理C.7 で飽和した微分像を微分像で割った商はコホモロジーのねじれ群。 -/
def torsionEquiv :
    (saturatedImage C n i j ⧸ ((integralLattice C (n-1) i).map
      ((realD C (n-1) n i j).restrictScalars ℤ)).comap (saturatedImage C n i j).subtype) ≃ₗ[ℤ]
      Submodule.torsion ℤ (C.homology n) :=
  Lattice.latticeQuotientEquiv (image_le_saturatedImage C n i j) (torsionClass C n i j k a b c)
    (torsionClass_eq_zero C n i j k a b c) (torsionClass_surjective C n i j k a b c)

/-- 定理C.7 の商同型を代表で計算する。 -/
theorem torsionEquiv_mk (x : saturatedImage C n i j) :
    torsionEquiv C n i j k a b c (Submodule.Quotient.mk x) =
      torsionClass C n i j k a b c x := rfl

/-- 定理C.7 の t。元の複体の整数コホモロジーのねじれ部分群の位数。 -/
abbrev torsionOrder := Nat.card (Submodule.torsion ℤ (C.homology n))

include k a b c in
/-- 定理C.7 の t が微分像の飽和微分像に対する指数に等しいこと。
直後の項の基底は整数代表の閉性を保証する。 -/
theorem index_eq_torsionOrder :
    ((integralLattice C (n-1) i).map
      ((realD C (n-1) n i j).restrictScalars ℤ)).toAddSubgroup.relIndex
        (saturatedImage C n i j).toAddSubgroup = torsionOrder C n :=
  Nat.card_congr (torsionEquiv C n i j k a b c).toEquiv

end SHIGURE.IntegerRegulator
