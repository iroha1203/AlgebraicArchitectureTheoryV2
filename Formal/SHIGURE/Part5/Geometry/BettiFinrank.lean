import Formal.SHIGURE.Part5.Diagnostics.CellHomology
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# 補題D.4　一次コホモロジーの次元と二つの微分の階数

## Implementation notes

`cohomologyIso` の商表示で、次数 0 の微分の像を次数 1 の閉元の空間に取る。
閉元の包含でこの像を元の空間に戻しても次元は変わらない。これを使って
本文の引き算を自然数の加法等式で表し、二つの階数の和の上界も同時に得る。
-/

universe u

namespace SHIGURE.Diagnostic.Betti

open Module

/-- 補題D.4 の三項の次元計算。体 `K` と複体 `D` は剰余体とそこでの局所代表の
特殊化に対応する。有限次元性は次数 1 の有限階数自由性から得られ、二つの微分の
合成零は複体条件から従う。負の次数に関する仮定は使わない。 -/
theorem finrank_homology {K : Type*} [Field K] (D : CochainComplex (ModuleCat.{u} K) ℤ)
    [FiniteDimensional K (D.X 1)] :
    finrank K (D.homology 1) + finrank K (LinearMap.range (D.d 0 1).hom) +
      finrank K (LinearMap.range (D.d 1 2).hom) = finrank K (D.X 1) := by
  let Z := LinearMap.ker (D.d 1 2).hom
  let W : Submodule K Z := LinearMap.range (D.sc' 0 1 2).moduleCatToCycles
  have hW : W.map Z.subtype = LinearMap.range (D.d 0 1).hom := by
    unfold W
    rw [← LinearMap.range_comp]
    rfl
  have hH : finrank K (D.homology 1) = finrank K (Z ⧸ W) :=
    (cohomologyIso D 1).toLinearEquiv.finrank_eq
  rw [hH, ← hW, Submodule.finrank_map_subtype_eq, W.finrank_quotient_add_finrank, add_comm]
  exact (D.d 1 2).hom.finrank_range_add_finrank_ker

end SHIGURE.Diagnostic.Betti
