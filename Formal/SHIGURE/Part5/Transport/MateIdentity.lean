import Formal.SHIGURE.Part5.Transport.MatePaste

/-!
# 定理15.2　恒等正方形

## Implementation notes

横方向では随伴の三角恒等式、縦方向では恒等随伴を計算する。任意に選ばれた恒等辺への移送も示す。
-/

open CategoryTheory
open CategoryTheory.Functor

noncomputable section
namespace SHIGURE.Transport.Beck

variable {A B C E : Type*} [Category A] [Category B] [Category C] [Category E]
  {P : A ⥤ B} {R : B ⥤ A} {T : C ⥤ E} {U : E ⥤ C} {Q : A ⥤ C} {S : B ⥤ E}
  (p : P ⊣ R) (t : T ⊣ U)

/-- 横恒等の mate は右随伴の縦恒等。 -/
theorem h_identity :
    correspondence p p (TwoSquare.hId P).natTrans = (TwoSquare.vId R).natTrans := by
  change (mateEquiv p p (TwoSquare.hId P)).natTrans = _
  ext X
  simp [mateEquiv, TwoSquare.hId, TwoSquare.vId]

/-- 縦恒等の mate は同じ関手の横恒等。 -/
theorem v_identity (Q : A ⥤ C) :
    correspondence Adjunction.id Adjunction.id (TwoSquare.vId Q).natTrans =
      (TwoSquare.hId Q).natTrans := by
  change (mateEquiv Adjunction.id Adjunction.id (TwoSquare.vId Q)).natTrans = _
  ext X
  simp [mateEquiv, TwoSquare.hId, TwoSquare.vId, Adjunction.id]

/-- 随伴を変えずに上下の恒等辺を取り替える。 -/
theorem h_unit {I : A ⥤ A} {J : B ⥤ B} (i : 𝟭 A ⟶ I) (j : 𝟭 B ⟶ J)
    {τ : I ⋙ P ⟶ P ⋙ J}
    (h : (i ◫ 𝟙 P) ≫ τ = (TwoSquare.hId P).natTrans ≫ (𝟙 P ◫ j)) :
    (𝟙 R ◫ i) ≫ correspondence p p τ = (TwoSquare.vId R).natTrans ≫ (j ◫ 𝟙 R) := by
  rw [← h_identity p]
  exact horizontal p p i j h

/-- 左右の恒等辺に選ばれた随伴での比較。 -/
theorem v_unit {I D : A ⥤ A} {J W : C ⥤ C} (a : I ⊣ D) (b : J ⊣ W)
    (i : 𝟭 A ≅ I) (j : 𝟭 C ≅ J) {τ : Q ⋙ J ⟶ I ⋙ Q}
    (h : (𝟙 Q ◫ j.hom) ≫ τ = (TwoSquare.vId Q).natTrans ≫ (i.hom ◫ 𝟙 Q)) :
    ((rightIso Adjunction.id a i).hom ◫ 𝟙 Q) ≫ correspondence a b τ =
      (TwoSquare.hId Q).natTrans ≫ (𝟙 Q ◫ (rightIso Adjunction.id b j).hom) := by
  rw [← v_identity]
  exact replace Adjunction.id Adjunction.id a b _ _ i j h

end SHIGURE.Transport.Beck
