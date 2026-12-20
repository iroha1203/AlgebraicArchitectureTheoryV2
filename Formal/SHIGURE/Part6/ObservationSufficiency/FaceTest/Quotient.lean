import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Coordinates
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Closed

/-!
# 20.6 節　計算した商と第 V 部の一次コホモロジー

## Implementation notes

計算した座標と、整数次数の複体の標準射を閉元上で比べる。どちらも全射で
核が零次微分の像に等しいことから線形同値を得る。この同値は正当性の証明だけに使い、
実行時の各座標への移動には辺上の計算を用いる。
-/

namespace SHIGURE.LawSupport.FaceTest.Numbers

open Diagnostic
universe u r

noncomputable section

variable {K : Cells.{u}} (b : Numbers K) (k : Type r) [Field k] [DecidableEq k]

/-- 定義16.1 の閉元に二回の消去で得た座標を割り当てる。 -/
def readClass : LinearMap.ker ((K.cochains k).d 1 (1+1)).hom →ₗ[k] (Fin (b.dimension k) → k) :=
  (b.coordinates k).comp (LinearMap.ker ((K.cochains k).d 1 (1+1)).hom).subtype

/-- 各座標に対する閉元の代表。 -/
def closedRep (u : Fin (b.dimension k) → k) :
    LinearMap.ker ((K.cochains k).d 1 (1+1)).hom :=
  ⟨b.representative k u, (closed_iff k K _).mpr (b.representative_closed k u)⟩

/-- 閉元の代表が各座標に対して求まるので、座標は全射となる。 -/
theorem readClass_surjective : Function.Surjective (b.readClass k) :=
  fun u => ⟨b.closedRep k u, b.coordinates_representative k u⟩

/-- 計算した座標の核は第 V 部の一次の類を与える写像の核と同じ。 -/
theorem readClass_kernel :
    LinearMap.ker (classOf (K.cochains k) 1) = LinearMap.ker (b.readClass k) := by
  ext x
  rw [LinearMap.mem_ker, class_zero, LinearMap.mem_ker]
  exact (b.coordinates_zero k x.val ((closed_iff k K _).mp x.property)).symm

/-- 20.6 節。計算した商の座標は定義16.1 の H¹ の線形座標である。 -/
def basisEquiv : (K.cochains k).homology 1 ≃ₗ[k] (Fin (b.dimension k) → k) :=
  ((classOf _ 1).quotKerEquivOfSurjective (classOf_surjective _ _)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (b.readClass_kernel k) ≪≫ₗ
    (b.readClass k).quotKerEquivOfSurjective (b.readClass_surjective k)

/-- 閉元の類から座標への変換は計算可能な式に等しい。 -/
theorem basisEquiv_classOf (x : LinearMap.ker ((K.cochains k).d 1 (1+1)).hom) :
    b.basisEquiv k (classOf (K.cochains k) 1 x) = b.coordinates k x.val := by
  simp only [basisEquiv, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- 座標から類への変換は計算した代表の類を取る操作に等しい。 -/
theorem basisEquiv_symm (u : Fin (b.dimension k) → k) :
    (b.basisEquiv k).symm u = classOf (K.cochains k) 1 (b.closedRep k u) := by
  apply (b.basisEquiv k).injective
  rw [LinearEquiv.apply_symm_apply, basisEquiv_classOf]
  exact (b.coordinates_representative k u).symm

end
end SHIGURE.LawSupport.FaceTest.Numbers
