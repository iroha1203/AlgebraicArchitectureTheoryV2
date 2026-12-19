import Formal.SHIGURE.Part5.Transport.MateFormula
import Formal.SHIGURE.Part5.Transport.MixedPaths

/-!
# 設定15.1　多重線形等式理論と係数の混合正方形

## Implementation notes

第14章で生成した解釈・係数変更の随伴と、底射の合成に付随する標準同型を用いる。比較の向きは上辺、右辺の順から左辺、下辺の順へ取る。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Beck
open Multilinear.Mixed
open Multilinear.Mixed.Base

variable {k : Type u} [CommRing k] {A B C E : Base k}
  (p : A ⟶ B) (q : A ⟶ C) (s : B ⟶ E) (t : C ⟶ E)

/-- 命題14.6c の二つの合成比較から定まる自然同型。 -/
def mixedIso (e : p ≫ s = q ≫ t) :
    push q ⋙ push t ≅ push p ⋙ push s :=
  squareIso q t p s e.symm

/-- 上辺と右辺の合成を底で同定し、両側の合成比較をつなぐ。 -/
theorem mixedIso_eq (e : p ≫ s = q ≫ t) :
    mixedIso p q s t e =
      Base.comp q t ≪≫ eqToIso (congrArg push e.symm) ≪≫ (Base.comp p s).symm := rfl

/-- 定理15.2 の比較を実際の混合底圏の四つの辺に適用する。 -/
def mixedMap (e : p ≫ s = q ≫ t) :
    direct (pull p) (push q) ⟶ via (push s) (pull t) :=
  generated (adj p) (adj t) (mixedIso p q s t e)

/-- 非可逆なモデル射に対する混合比較の可換性。 -/
theorem mixed_naturality (e : p ≫ s = q ≫ t) {X Y : Fiber B} (h : X ⟶ Y) :
    (push q).map ((pull p).map h) ≫ (mixedMap p q s t e).app Y =
      (mixedMap p q s t e).app X ≫ (pull t).map ((push s).map h) :=
  naturality (adj p) (adj t) (mixedIso p q s t e) h

end SHIGURE.Transport.Beck
