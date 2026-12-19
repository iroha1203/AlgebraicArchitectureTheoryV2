import Formal.SHIGURE.Part5.Transport.ConstraintTensorMatches
import Formal.SHIGURE.Part5.Transport.ConstraintTensorCut
import Formal.SHIGURE.Part5.Transport.RestrictionLabel

/-!
# 構成14.10c　有限自由テンソルの生記録と比較行列の宣言制限

## Implementation notes

元の多項式表示に対する任意の宣言選択を使う。制限前後でそれぞれの操作と量に
多重線形性を課し、残る成分がこの条件を保つことを入力位置ごとに検査する。
-/

open CategoryTheory

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Tensor

open Restriction (Plan smaller)
open Intertwining

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] {D : Input k}

variable (C : Plan D)

/-- 残した操作・量にテンソル条件を課す表示へ全配列と逆元欄を移す。 -/
def rawSelect (x : Raw (input D) R) : Raw (input (smaller C)) R :=
  wrap (smaller C) (Restriction.rawSelect C ((rawEquiv D R).symm x))

/-- 設定14.9(4) の制限は任意の生記録で係数変更と交換する。 -/
theorem rawSelect_change [Algebra k R] [Algebra k S] (b : R →ₐ[k] S)
    (x : Raw (input D) R) :
    rawSelect C (rawMap (input D) b x) = rawMap (input (smaller C)) b (rawSelect C x) :=
  congrArg (wrap (smaller C)) (Restriction.rawSelect_change C b ((rawEquiv D R).symm x))

/-- 元の残差と各入力位置の次数条件を合わせて許容性を保つ。 -/
theorem valid_select [Algebra k R] {x : Raw (input D) R} (h : valid (input D) x) :
    valid (input (smaller C)) (rawSelect C x) := by
  let y := (rawEquiv D R).symm x
  obtain ⟨p,q⟩ := (valid_iff D y).mp h
  exact (valid_iff (smaller C) (Restriction.rawSelect C y)).mpr
    ⟨Restriction.valid_select C p, rawCut_tensor (C.atIndex y.index) q⟩

variable {i j l : D.Index}

/-- どの記録間でも翻訳を保持し、選択した sort に沿って行列と逆行列を取り出す。 -/
def labelSelect (f : Label (input D) R i j) : Label (input (smaller C)) R i j :=
  (labels (smaller C)).symm (Restriction.labelSelect C (labels D f))

/-- 全比較行列での設定14.9(4) の可換式。 -/
theorem labelSelect_map (b : R →+* S) (f : Label (input D) R i j) :
    labelSelect C (f.map b) = (labelSelect C f).map b :=
  (labels (smaller C)).injective (Restriction.labelSelect_map C b (labels D f))

/-- 恒等翻訳と単位行列を保つ。 -/
theorem labelSelect_identity (i : D.Index) :
    labelSelect C (Label.identity (input D) R i) = Label.identity (input (smaller C)) R i :=
  (labels (smaller C)).injective (Restriction.labelSelect_identity C i)

/-- 翻訳と比較行列の合成を保つ。 -/
theorem labelSelect_trans (f : Label (input D) R i j) (g : Label (input D) R j l) :
    labelSelect C (f.trans g) = (labelSelect C f).trans (labelSelect C g) :=
  (labels (smaller C)).injective (Restriction.labelSelect_trans C (labels D f) (labels D g))

/-- 逆向きの翻訳と逆行列を保つ。 -/
theorem labelSelect_symm (f : Label (input D) R i j) :
    labelSelect C f.symm = (labelSelect C f).symm :=
  (labels (smaller C)).injective (Restriction.labelSelect_symm C (labels D f))

end SHIGURE.Transport.Constraint.Tensor
