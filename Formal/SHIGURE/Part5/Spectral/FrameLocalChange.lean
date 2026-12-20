import Formal.SHIGURE.Part5.Spectral.FrameLocal
import Formal.SHIGURE.Part5.Spectral.FrameChange

/-!
# 構成D.7・定理D.8　局所特性多項式の独立性と基底変更

## Implementation notes

第6章の自由加群層の比較同型と引き戻しの合成同型で、任意の試験射上に
フレームを作る。引き戻したフレームでの計算と共役不変性を分けておくと、
被覆の重なりで二つのフレームを同一視せずに多項式を比較できる。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.RealizationFamilies

noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

variable {B T T' U : Scheme.{u}} {M : B.Modules} {n : ℕ} (A : End M) (f : T ⟶ B)
  (e : Marked.freeModuleSheaf T n ≅ (Scheme.Modules.pullback f).obj M)

/-- 構成D.7 の各因子がフレームの選択に依存しないことを示す。
第6章の同じ階数の二つのフレームの差に式 (6.4) の共役不変性を適用する。 -/
theorem frameChar_eq_of_frame
    (e' : Marked.freeModuleSheaf T n ≅ (Scheme.Modules.pullback f).obj M) :
    frameChar A f e = frameChar A f e' := by
  have h : inFrame A f e =
      (e ≪≫ e'.symm).hom ≫ inFrame A f e' ≫ (e ≪≫ e'.symm).inv := by
    simp only [inFrame_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Category.assoc, Iso.inv_hom_id_assoc]
  exact (congrArg (freeChar T n) h).trans (freeChar_conj T n (e ≪≫ e'.symm) _)

/-- 構成D.7 の貼り合わせ用の補題。重なり上で一致する二つの試験射について、
各引き戻し上の任意のフレームで局所特性多項式を比較できる。 -/
theorem frameChar_eq_of_eq (f' : T ⟶ B)
    (e' : Marked.freeModuleSheaf T n ≅ (Scheme.Modules.pullback f').obj M) (h : f = f') :
    frameChar A f e = frameChar A f' e' := by
  subst f'
  exact frameChar_eq_of_frame A f e e'

/-- 定理D.8 の任意の試験射 `g` 上に、第6章のフレーム `e` を引き戻す。 -/
def pullbackFrame (g : U ⟶ T) :
    Marked.freeModuleSheaf U n ≅ (Scheme.Modules.pullback (g ≫ f)).obj M :=
  (SchemeDescent.freeModuleSheafPullbackIso g n).symm ≪≫
    (Scheme.Modules.pullback g).mapIso e ≪≫ (Scheme.Modules.pullbackComp g f).app M

/-- 定理D.8 の基底変更用の計算規則。構成D.7 の自己射の引き戻しを、
試験射 `g` 上に引き戻したフレームで表す。 -/
theorem inFrame_pullbackFrame (g : U ⟶ T) :
    inFrame A (g ≫ f) (pullbackFrame f e g) =
      (SchemeDescent.freeModuleSheafPullbackIso g n).inv ≫
        (Scheme.Modules.pullback g).map (inFrame A f e) ≫
          (SchemeDescent.freeModuleSheafPullbackIso g n).hom := by
  simp only [inFrame_eq, pullbackFrame, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Functor.map_comp, Category.assoc]
  rw [(Scheme.Modules.pullbackComp g f).inv.naturality_assoc, Iso.hom_inv_id_app_assoc,
    Functor.comp_map]

/-- 定理D.8・16.32 の任意基底変更に用いる補題。試験射 `g` の先で
構成D.7 の指定階数のフレームを任意に選び直しても各因子は係数の引き戻しになる。 -/
theorem frameChar_map (g : U ⟶ T)
    (e' : Marked.freeModuleSheaf U n ≅ (Scheme.Modules.pullback (g ≫ f)).obj M) :
    (frameChar A f e).map g.appTop.hom = frameChar A (g ≫ f) e' := by
  refine Eq.trans ?_ (frameChar_eq_of_frame A (g ≫ f) (pullbackFrame f e g) e')
  exact (freeChar_pullback g n (inFrame A f e)).symm.trans
    (congrArg (freeChar U n) (inFrame_pullbackFrame A f e g).symm)

/-- 構成D.7 の貼り合わせと定理D.8 の基底変更の共通補題。試験射の正方形の
可換性だけで二つの局所多項式を比較する。被覆の重なりでは引き戻しの条件がこれを与える。 -/
theorem frameChar_map_eq_of_comm (f' : T' ⟶ B)
    (e' : Marked.freeModuleSheaf T' n ≅ (Scheme.Modules.pullback f').obj M)
    (g : U ⟶ T) (g' : U ⟶ T') (h : g ≫ f = g' ≫ f') :
    (frameChar A f e).map g.appTop.hom = (frameChar A f' e').map g'.appTop.hom := by
  rw [frameChar_map A f e g (pullbackFrame f e g),
    frameChar_map A f' e' g' (pullbackFrame f' e' g')]
  exact frameChar_eq_of_eq A _ _ _ _ h

end SHIGURE.Diagnostic.Spectral
