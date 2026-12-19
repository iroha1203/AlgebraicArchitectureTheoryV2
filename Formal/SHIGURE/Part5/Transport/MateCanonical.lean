import Formal.SHIGURE.Part5.Transport.MateCompare
import Formal.SHIGURE.Part5.Transport.MixedHorizontal

/-!
# 定理15.2　混合底圏の標準同型との整合

## Implementation notes

四つの制限関手を等しい関手で置き換え、左随伴を選び直す。水平合成と標準同型の推移性から順方向の比較の整合を導く。
-/

open CategoryTheory
open CategoryTheory.Functor
open SHIGURE.Transport.Multilinear.Mixed

noncomputable section
namespace SHIGURE.Transport.Beck

variable {A B C E : Type*} [Category A] [Category B] [Category C] [Category E]
  {P : A ⥤ B} {R : B ⥤ A} {T : C ⥤ E} {U : E ⥤ C} {Q : A ⥤ C} {S : B ⥤ E}
  (p : P ⊣ R) (t : T ⊣ U)
  {P' : A ⥤ B} {R' : B ⥤ A} {T' : C ⥤ E} {U' : E ⥤ C} {Q' : A ⥤ C} {S' : B ⥤ E}
  (p' : P' ⊣ R') (t' : T' ⊣ U')
  {H H' : C ⥤ A} {V V' : E ⥤ B} (q : Q ⊣ H) (s : S ⊣ V) (q' : Q' ⊣ H') (s' : S' ⊣ V')

/-- 標準同型の水平合成を自然変換で計算する。 -/
theorem canonical_hom (i : R = R') (j : V = V') :
    (canonical p p' i).hom ◫ (canonical s s' j).hom =
      (canonical (p.comp s) (p'.comp s') (by rw [i, j])).hom := by
  rw [← canonical_horizontal p p' i s s' j]
  ext X
  simp only [NatTrans.hcomp_app, Iso.trans_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom,
    NatTrans.comp_app, whiskerRight_app, whiskerLeft_app]
  exact ((canonical s s' j).hom.naturality _).symm

/-- 混合底で四辺の随伴を個別に選び直したときの順方向の比較。 -/
theorem canonical_square (i : R = R') (j : H = H') (k : V = V') (l : U = U')
    (e : U ⋙ H = V ⋙ R) (f : U' ⋙ H' = V' ⋙ R') :
    ((canonical q q' j).hom ◫ (canonical t t' l).hom) ≫
        (canonical (q'.comp t') (p'.comp s') f).hom =
      (canonical (q.comp t) (p.comp s) e).hom ≫
        ((canonical p p' i).hom ◫ (canonical s s' k).hom) := by
  rw [canonical_hom, canonical_hom, ← Iso.trans_hom, ← Iso.trans_hom,
    canonical_trans, canonical_trans]

/-- 混合底で四辺を取り替えた場合の mate の一致。 -/
theorem canonical_change (i : R = R') (j : H = H') (k : V = V') (l : U = U')
    (e : U ⋙ H = V ⋙ R) (f : U' ⋙ H' = V' ⋙ R') :
    (eqToHom i ◫ (canonical q q' j).hom) ≫
        generated p' t' (canonical (q'.comp t') (p'.comp s') f) =
      generated p t (canonical (q.comp t) (p.comp s) e) ≫
        ((canonical s s' k).hom ◫ eqToHom l) := by
  subst R' U'
  refine compare p t p' t' _ _ _ _ (eqToHom rfl) (eqToHom rfl) ?_ ?_
    (canonical_square p t p' t' q s q' s' rfl j k rfl e f)
  · intro X
    simp only [eqToHom_refl, NatTrans.id_app, Functor.map_id, Category.id_comp]
    exact Adjunction.leftAdjointUniq_hom_app_counit p p' X
  · intro X
    simp only [eqToHom_refl, NatTrans.id_app]
    change _ ≫ 𝟙 (U.obj (T.obj X)) ≫ U.map ((t.leftAdjointUniq t').hom.app X) = _
    rw [Category.id_comp]
    exact Adjunction.unit_leftAdjointUniq_hom_app t t' X

end SHIGURE.Transport.Beck
