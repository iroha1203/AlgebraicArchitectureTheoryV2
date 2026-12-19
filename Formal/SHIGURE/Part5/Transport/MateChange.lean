import Formal.SHIGURE.Part5.Transport.MateFormula

/-!
# 定理15.2　合成比較の取り替えと余単位

## Implementation notes

縦二辺の随伴のうち左の余単位を先に適用し、右の随伴で転置する前の比較を照合する。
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

/-- 順方向の可換式を左辺の余単位で評価する。 -/
theorem counit_square
    (c : ∀ X, i.app (R.obj X) ≫ P'.map (r.app X) ≫ p'.counit.app X = p.counit.app X)
    (h : (j ◫ l) ≫ τ = σ ≫ (i ◫ k)) (X : B) :
    l.app (Q.obj (R.obj X)) ≫ T'.map ((r ◫ j).app X) ≫ τ.app (R'.obj X) ≫
      S'.map (p'.counit.app X) =
    σ.app (R.obj X) ≫ S.map (p.counit.app X) ≫ k.app X := by
  have n := τ.naturality (r.app X)
  have e := NatTrans.congr_app h (R.obj X)
  simp only [CategoryTheory.Functor.comp_map] at n
  simp only [NatTrans.comp_app, NatTrans.hcomp_app, Category.assoc] at e
  rw [NatTrans.hcomp_app, T'.map_comp, Category.assoc, ← Category.assoc (T'.map (Q'.map _)),
    n, Category.assoc, ← Category.assoc (T'.map (j.app _)), ← Category.assoc, e]
  simp only [Category.assoc, ← S'.map_comp, c]
  exact congrArg (σ.app (R.obj X) ≫ ·) (k.naturality (p.counit.app X)).symm

end SHIGURE.Transport.Beck
