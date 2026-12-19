import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# 設定15.1・定理15.2　生成された比較

## Implementation notes

四隅を左上、左下、右上、右下の順で A,B,C,E と置く。縦辺の随伴 p,t を使って横辺 Q,S の間で向きを変える。自然変換全体を扱い、辺の可逆性は仮定しない。
-/

open CategoryTheory
open CategoryTheory.Functor

noncomputable section
namespace SHIGURE.Transport.Beck

variable {A B C E : Type*} [Category A] [Category B] [Category C] [Category E]
  {P : A ⥤ B} {R : B ⥤ A} {T : C ⥤ E} {U : E ⥤ C} {Q : A ⥤ C} {S : B ⥤ E}
  (p : P ⊣ R) (t : T ⊣ U)

/-- 左下から右上へ、左辺を逆にたどり上辺で送る関手。 -/
abbrev direct (R : B ⥤ A) (Q : A ⥤ C) := R ⋙ Q

/-- 左下から右上へ、下辺で送り右辺を逆にたどる関手。 -/
abbrev via (S : B ⥤ E) (U : E ⥤ C) := S ⋙ U

/-- 二随伴の Hom 対応から得られる自然変換全体の全単射。 -/
def correspondence :
    (Q ⋙ T ⟶ P ⋙ S) ≃ (direct R Q ⟶ via S U) where
  toFun a := (mateEquiv p t (G := Q) (H := S) a).natTrans
  invFun b := ((mateEquiv p t (G := Q) (H := S)).symm b).natTrans
  left_inv a := (mateEquiv p t (G := Q) (H := S)).left_inv a
  right_inv b := (mateEquiv p t (G := Q) (H := S)).right_inv b

/-- 順方向の合成比較から生成する Beck–Chevalley 比較。 -/
def generated (σ : Q ⋙ T ≅ P ⋙ S) : direct R Q ⟶ via S U :=
  correspondence p t σ.hom

/-- 任意の意味射について成立する可換式。 -/
theorem naturality (σ : Q ⋙ T ≅ P ⋙ S) {X Y : B} (h : X ⟶ Y) :
    Q.map (R.map h) ≫ (generated p t σ).app Y =
      (generated p t σ).app X ≫ U.map (S.map h) :=
  (generated p t σ).naturality h

/-- 順方向の比較に戻る自然変換は一意に定まる。 -/
theorem unique (σ : Q ⋙ T ≅ P ⋙ S) (a : direct R Q ⟶ via S U) :
    (correspondence p t).symm a = σ.hom ↔ a = generated p t σ :=
  (correspondence p t).symm_apply_eq

end SHIGURE.Transport.Beck
