import Formal.SHIGURE.Part5.Transport.Mate

/-!
# 定理15.2　単位・余単位と Hom 対応の成分計算

## Implementation notes

順方向の変換からの生成と逆の復元をどちらも成分で展開し、随伴の Hom 全単射からの式と照合する。
-/

open CategoryTheory
open CategoryTheory.Functor

noncomputable section
namespace SHIGURE.Transport.Beck

variable {A B C E : Type*} [Category A] [Category B] [Category C] [Category E]
  {P : A ⥤ B} {R : B ⥤ A} {T : C ⥤ E} {U : E ⥤ C} {Q : A ⥤ C} {S : B ⥤ E}
  (p : P ⊣ R) (t : T ⊣ U)

/-- 左の余単位の像を合成し、右の随伴で転置する。 -/
theorem correspondence_app (a : Q ⋙ T ⟶ P ⋙ S) (X : B) :
    (correspondence p t a).app X =
      t.unit.app (Q.obj (R.obj X)) ≫ U.map (a.app (R.obj X)) ≫ U.map (S.map (p.counit.app X)) := by
  change (mateEquiv p t (G := Q) (H := S) a).natTrans.app X = _
  simp [mateEquiv]

/-- 左の単位を挿入し、右の余単位で元へ戻す計算。 -/
theorem reverse_app (a : direct R Q ⟶ via S U) (X : A) :
    ((correspondence p t).symm a).app X =
      T.map (Q.map (p.unit.app X)) ≫ T.map (a.app (P.obj X)) ≫ t.counit.app (S.obj (P.obj X)) := by
  change ((mateEquiv p t (G := Q) (H := S)).symm a).natTrans.app X = _
  simp [mateEquiv]

/-- 生成された比較の単位・余単位を用いた三段の式。 -/
theorem generated_app (σ : Q ⋙ T ≅ P ⋙ S) (X : B) :
    (generated p t σ).app X =
      t.unit.app (Q.obj (R.obj X)) ≫ U.map (σ.hom.app (R.obj X)) ≫
        U.map (S.map (p.counit.app X)) :=
  correspondence_app p t σ.hom X

/-- 右辺の随伴による Hom 対応での特徴づけ。 -/
theorem hom_formula (σ : Q ⋙ T ≅ P ⋙ S) (X : B) :
    (generated p t σ).app X = t.homEquiv _ _
      (σ.hom.app (R.obj X) ≫ S.map (p.counit.app X)) := by
  rw [generated_app, Adjunction.homEquiv_unit, Functor.map_comp]

end SHIGURE.Transport.Beck
