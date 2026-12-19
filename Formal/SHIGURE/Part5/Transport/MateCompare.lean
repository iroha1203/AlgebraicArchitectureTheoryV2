import Formal.SHIGURE.Part5.Transport.MateChange

/-!
# 定理15.2　随伴と順方向の比較の取り替え

## Implementation notes

単位と余単位の成分に整合する写像を用いる。右随伴の向きを明示し、四辺全てを同時に変更できる。
-/

open CategoryTheory
open CategoryTheory.Functor

noncomputable section
namespace SHIGURE.Transport.Beck

variable {A B C E : Type*} [Category A] [Category B] [Category C] [Category E]
  {P : A ⥤ B} {R : B ⥤ A} {T : C ⥤ E} {U : E ⥤ C} {Q : A ⥤ C} {S : B ⥤ E}
  (p : P ⊣ R) (t : T ⊣ U)
  {P' : A ⥤ B} {R' : B ⥤ A} {T' : C ⥤ E} {U' : E ⥤ C} {Q' : A ⥤ C} {S' : B ⥤ E}
  (p' : P' ⊣ R') (t' : T' ⊣ U')
  {σ : Q ⋙ T ⟶ P ⋙ S} {τ : Q' ⋙ T' ⟶ P' ⋙ S'}
  (i : P ⟶ P') (j : Q ⟶ Q') (k : S ⟶ S') (l : T ⟶ T') (r : R ⟶ R') (u : U ⟶ U')

/-- 右辺の随伴で転置した可換式。 -/
theorem transpose_square
    (d : ∀ Z, t.unit.app Z ≫ u.app (T.obj Z) ≫ U'.map (l.app Z) = t'.unit.app Z)
    {X X' : C} {Y Y' : E} (a : T.obj X ⟶ Y) (b : T'.obj X' ⟶ Y')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (e : l.app X ≫ T'.map f ≫ b = a ≫ g) :
    f ≫ t'.homEquiv _ _ b = t.homEquiv _ _ a ≫ u.app Y ≫ U'.map g := by
  have n : f ≫ t'.unit.app X' = t'.unit.app X ≫ U'.map (T'.map f) := t'.unit.naturality f
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← Category.assoc, n, ← d]
  simp only [Category.assoc, ← U'.map_comp, e]
  rw [← Category.assoc (U.map a), u.naturality a, Category.assoc, ← U'.map_comp]

/-- 定理15.2 の標準同型変更。二つの随伴の単位・余単位と順方向の正方形から導く。 -/
theorem compare
    (c : ∀ X, i.app (R.obj X) ≫ P'.map (r.app X) ≫ p'.counit.app X = p.counit.app X)
    (d : ∀ Z, t.unit.app Z ≫ u.app (T.obj Z) ≫ U'.map (l.app Z) = t'.unit.app Z)
    (h : (j ◫ l) ≫ τ = σ ≫ (i ◫ k)) :
    (r ◫ j) ≫ correspondence p' t' τ = correspondence p t σ ≫ (k ◫ u) := by
  ext X
  have q := transpose_square t t' l u d _ _ _ _ (counit_square p p' i j k l r c h X)
  simp only [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, Category.assoc] at q
  simp only [NatTrans.comp_app, correspondence_app, NatTrans.hcomp_app, Category.assoc]
  erw [NatTrans.naturality_assoc u (S.map (p.counit.app X))]
  simpa only [NatTrans.hcomp_app, Category.assoc] using q

end SHIGURE.Transport.Beck
