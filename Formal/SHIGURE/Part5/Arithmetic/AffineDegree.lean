import Formal.SHIGURE.Part5.Arithmetic.ScopedTest

/-!
# 例16.30　整数次数の修復方程式

## Implementation notes

二倍比較と合同判定で同じ整数複体を用いるため、構成16.28 の座標を整数アフィン群の実際の補正座標に合成する。微分の符号を保って右辺を −δ とする。
-/

noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine
open SHIGURE.Ariadne.Integral

/-- 例16.30 の塔の許可複体を構成16.28 に従い整数次数で表示する。 -/
abbrev integral (t : ℤ) := complex design (diagram t) Set.univ

/-- 例16.30 の候補辺の整数座標。 -/
def oneCoord (t : ℤ) : ℤ ≃+ (integral t).X 1 :=
  (edgeEquiv t).trans (Integral.edges design (diagram t) Set.univ).symm

/-- 例16.30 の面の整数座標。 -/
def twoCoord (t : ℤ) : ℤ ≃+ (integral t).X 2 :=
  (faceEquiv t).trans (faces design (diagram t) Set.univ).symm

/-- 例16.30 の微分は構成16.28 で整数次数に移した後も −2 倍。 -/
theorem d_oneCoord (t m : ℤ) :
    ((integral t).d 1 2).hom (oneCoord t m) = twoCoord t (-2*m) := by
  apply (faces design (diagram t) Set.univ).injective
  rw [d1_apply, oneCoord, twoCoord, AddEquiv.trans_apply, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, d1_edgeEquiv]

/-- 例16.30 の右辺 −δ は面の整数座標 t。 -/
theorem exampleTarget_val (t : ℤ) : (exampleTarget t).val = twoCoord t t := by
  apply (faces design (diagram t) Set.univ).injective
  rw [exampleTarget, faces_target, defect_eq, map_neg, neg_neg,
    twoCoord, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

/-- 例16.30 で 3 セルがないことを整数複体の零項として使う。 -/
theorem three_trivial (t : ℤ) : Subsingleton ((integral t).X 3) := by
  constructor
  intro x y
  apply (triples design (diagram t) Set.univ).injective
  apply Subtype.ext
  funext f
  exact Empty.elim f

end SHIGURE.Ariadne.IntegerAffine
