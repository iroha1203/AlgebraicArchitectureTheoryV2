import Formal.SHIGURE.Part5.Transport.MateCompare

/-!
# 定理15.2　随伴の標準同型

## Implementation notes

左随伴の自然同型から、Hom 対応で決まる右随伴の同型を復元する。順方向の比較の一致を与えれば、逆方向の同型を別に仮定する必要はない。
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

/-- 順方向の同型の逆から得る右随伴の比較。 -/
def rightIso (i : P ≅ P') : R ≅ R' := conjugateIsoEquiv p p' i.symm

/-- 標準同型で余単位を取り替えた結果。 -/
theorem counit_iso (i : P ≅ P') (X : B) :
    i.hom.app (R.obj X) ≫ P'.map ((rightIso p p' i).hom.app X) ≫ p'.counit.app X =
      p.counit.app X := by
  change _ ≫ P'.map ((conjugateEquiv p p' i.inv).app X) ≫ _ = _
  rw [conjugateEquiv_counit, Iso.hom_inv_id_app_assoc]

/-- 標準同型で単位を取り替えた結果。 -/
theorem unit_iso (i : P ≅ P') (X : A) :
    p.unit.app X ≫ (rightIso p p' i).hom.app (P.obj X) ≫ R'.map (i.hom.app X) =
      p'.unit.app X := by
  change _ ≫ (conjugateEquiv p p' i.inv).app _ ≫ _ = _
  rw [← Category.assoc, unit_conjugateEquiv, Category.assoc, ← R'.map_comp,
    Iso.inv_hom_id_app, R'.map_id]
  exact Category.comp_id _

/-- 順方向の四辺と二つの随伴を独立に取り替えたときの比較。 -/
theorem replace (i : P ≅ P') (l : T ≅ T')
    (h : (j ◫ l.hom) ≫ τ = σ ≫ (i.hom ◫ k)) :
    ((rightIso p p' i).hom ◫ j) ≫ correspondence p' t' τ =
      correspondence p t σ ≫ (k ◫ (rightIso t t' l).hom) :=
  compare p t p' t' _ _ _ _ _ _ (counit_iso p p' i) (unit_iso t t' l) h

end SHIGURE.Transport.Beck
