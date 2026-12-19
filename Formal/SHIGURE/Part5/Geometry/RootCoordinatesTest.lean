import Formal.SHIGURE.Part5.Geometry.RootCoordinates

/-!
# 補題D.1・D.6　根代数での冪等性の正負例

## Implementation notes

整数環の一次式から得た根代数を実際に有理数へ拡張する。評価写像で 2 の冪等性を否定し、入力の方程式が零にならないことを確認する。
-/

open Polynomial Module
open scoped TensorProduct
noncomputable section
namespace SHIGURE.FiniteRoot


/-- 補題D.6 の一次式 X の根代数の基底。 -/
def testBasis := (AdjoinRoot.powerBasis' (monic_X : (X : ℤ[X]).Monic)).basis

/-- 補題D.6 の方程式は有理数へ拡張しても単位元を受理する。 -/
theorem equations_one :
    equations testBasis (coordinates testBasis ℚ 1) = 0 :=
  (equations_zero_iff testBasis 1).mpr (one_mul _)

/-- 補題D.6 の方程式は同じ有理代数で 2 を排除する。 -/
theorem equations_two :
    equations testBasis (coordinates testBasis ℚ 2) ≠ 0 := by
  intro h
  have e := (equations_zero_iff testBasis _).mp h
  let g : AdjoinRoot (X : ℤ[X]) →ₐ[ℤ] ℚ :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId ℤ ℚ) 0 (by simp)
  let f := Algebra.TensorProduct.lift (AlgHom.id ℤ ℚ) g (fun _ _ => .all _ _)
  have he : (2 : ℚ) * 2 = 2 := by
    simpa only [map_mul, map_ofNat] using congrArg f (show (2 : ℚ ⊗[ℤ] AdjoinRoot (X : ℤ[X])) * 2 = 2 from e)
  norm_num at he

end SHIGURE.FiniteRoot
