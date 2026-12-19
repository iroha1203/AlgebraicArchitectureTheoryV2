import Formal.SHIGURE.Part5.Transport.MateConjugate

/-!
# 定理15.2　二つの正方形の貼り合わせ

## Implementation notes

横の二辺の取り替えは単位と余単位を変えない。縦の二辺の取り替えでは合成随伴の右辺を標準同型で移す。
-/

open CategoryTheory
open CategoryTheory.Functor

noncomputable section
namespace SHIGURE.Transport.Beck

variable {A B C E : Type*} [Category A] [Category B] [Category C] [Category E]
  {P : A ⥤ B} {R : B ⥤ A} {T : C ⥤ E} {U : E ⥤ C} {Q : A ⥤ C} {S : B ⥤ E}
  (p : P ⊣ R) (t : T ⊣ U)

/-- 横辺だけを同時に取り替えたときの比較。 -/
theorem horizontal {Q' : A ⥤ C} {S' : B ⥤ E}
    (j : Q ⟶ Q') (k : S ⟶ S') {σ : Q ⋙ T ⟶ P ⋙ S} {τ : Q' ⋙ T ⟶ P ⋙ S'}
    (h : (j ◫ 𝟙 T) ≫ τ = σ ≫ (𝟙 P ◫ k)) :
    (𝟙 R ◫ j) ≫ correspondence p t τ = correspondence p t σ ≫ (k ◫ 𝟙 U) :=
  compare p t p t _ j k _ (𝟙 R) (𝟙 U) (by intro; simp) (by intro; simp) h

variable {F G : Type*} [Category F] [Category G]

/-- 上下の合成比較で揃えると、外周の mate は二つの mate の貼り合わせになる。 -/
theorem h_paste {Q₂ : C ⥤ F} {S₂ : E ⥤ G} {W : F ⥤ G} {Z : G ⥤ F}
    (w : W ⊣ Z) (a : TwoSquare Q P T S) (b : TwoSquare Q₂ T W S₂)
    {Q' : A ⥤ F} {S' : B ⥤ G} (j : Q ⋙ Q₂ ⟶ Q') (k : S ⋙ S₂ ⟶ S')
    {τ : Q' ⋙ W ⟶ P ⋙ S'}
    (h : (j ◫ 𝟙 W) ≫ τ = (a.hComp b).natTrans ≫ (𝟙 P ◫ k)) :
    (𝟙 R ◫ j) ≫ correspondence p w τ =
      ((mateEquiv p t a).vComp (mateEquiv t w b)).natTrans ≫ (k ◫ 𝟙 Z) := by
  rw [← mateEquiv_vcomp]
  exact horizontal p w j k h

/-- 左右の合成比較で揃えると、外周の mate は逆順に貼った二つの mate に等しい。 -/
theorem v_paste {P₂ : B ⥤ F} {R₂ : F ⥤ B} {T₂ : E ⥤ G} {U₂ : G ⥤ E}
    {S₂ : F ⥤ G} (p₂ : P₂ ⊣ R₂) (t₂ : T₂ ⊣ U₂)
    (a : TwoSquare Q P T S) (b : TwoSquare S P₂ T₂ S₂)
    {P' : A ⥤ F} {R' : F ⥤ A} {T' : C ⥤ G} {U' : G ⥤ C}
    (p' : P' ⊣ R') (t' : T' ⊣ U') (i : P ⋙ P₂ ≅ P') (l : T ⋙ T₂ ≅ T')
    {τ : Q ⋙ T' ⟶ P' ⋙ S₂}
    (h : (𝟙 Q ◫ l.hom) ≫ τ = (a.vComp b).natTrans ≫ (i.hom ◫ 𝟙 S₂)) :
    ((rightIso (p.comp p₂) p' i).hom ◫ 𝟙 Q) ≫ correspondence p' t' τ =
      ((mateEquiv p₂ t₂ b).hComp (mateEquiv p t a)).natTrans ≫
        (𝟙 S₂ ◫ (rightIso (t.comp t₂) t' l).hom) := by
  rw [← mateEquiv_hcomp]
  exact replace (p.comp p₂) (t.comp t₂) p' t' _ _ i l h

end SHIGURE.Transport.Beck
