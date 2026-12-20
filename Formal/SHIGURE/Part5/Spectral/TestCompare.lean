import Formal.SHIGURE.Part5.Spectral.TestAbove
import Formal.SHIGURE.Part5.Spectral.TestIdentity

/-!
# 定理D.8・16.32　試験射の変更と近傍上の比較射

## Implementation notes

任意の試験射に沿って étale 近傍を引き戻し、その第一射影を `factor` で試験圏に
持ち上げる。基底の射だけでは試験射が決まらないため、標準射との合成も指定する。
恒等射や合成に沿う引き戻しの対象は標準同型で同定する。根スキームの射は
二つの射影で比較し、重根を持つ多項式についても補題D.6 の比較射を復元する。
-/

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (p : ∀ Y : P.FullSubcategory, Polynomial Γ(Y.obj.base, ⊤))
  (hp : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), (p Y).map f.hom.base.appTop.hom = p X)
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  {X Y : P.FullSubcategory} (f : X ⟶ Y) (U : Y.obj.base.Etale)

/-- 定理D.8 の任意の試験射に沿う近傍の変更。étale 制限への閉性は
商スタックの滑らかな試験では `smooth_restrict` から得る。 -/
def changeArrow :
    restrict stable X ((change f.hom.base).obj U) ⟶ restrict stable Y U :=
  factor stable (arrow stable X ((change f.hom.base).obj U) ≫ f)
    (changeFst f.hom.base U) (change_isPullback f.hom.base U).w.symm

/-- 定理D.8 の `changeArrow` の基底射。任意の試験射と étale 近傍に対し
`factor_base` で指定した射影を取り出す。 -/
theorem changeArrow_base :
    (changeArrow stable f U).hom.base = changeFst f.hom.base U :=
  factor_base _ _ _ _

/-- 定理D.8 の `changeArrow` と標準射の可換性。任意の試験射に対する
可換正方形は `change_isPullback` から得る。 -/
theorem changeArrow_arrow :
    changeArrow stable f U ≫ arrow stable Y U =
      arrow stable X ((change f.hom.base).obj U) ≫ f :=
  factor_arrow _ _ _ _

/-- 定理D.8 の近傍上の比較。構成D.7 の係数の自然性 `hp` と試験の étale 制限への
閉性 `stable` の下、試験射の引き起こす射が補題D.6 の基底変更の射に一致する。 -/
theorem aboveIso_inv_changeArrow :
    (aboveIso p hp stable X ((change f.hom.base).obj U)).inv ≫
      (roots p hp).map (changeArrow stable f U) =
    compareAbove (roots_isPullback p hp f) U ≫ (aboveIso p hp stable Y U).inv := by
  apply (roots_isPullback p hp (arrow stable Y U)).hom_ext
  · rw [Category.assoc, ← Functor.map_comp, changeArrow_arrow, Functor.map_comp,
      ← Category.assoc, aboveIso_inv_snd, Category.assoc, aboveIso_inv_snd]
    exact (compareAbove_snd (roots_isPullback p hp f) U).symm
  · rw [Category.assoc, (roots_isPullback p hp (changeArrow stable f U)).w, changeArrow_base,
      ← Category.assoc, aboveIso_inv_fst, Category.assoc, aboveIso_inv_fst, compareAbove_fst]

/-- 定理D.8 の `changeArrow` の自然性。任意の近傍の射について基底の可換性は
`change_map_isPullback` から、試験圏での一意性は `arrow_ext` から得る。 -/
theorem changeArrow_naturality {U V : Y.obj.base.Etale} (d : U ⟶ V) :
    changeArrow stable f U ≫ along stable Y d =
      along stable X ((change f.hom.base).map d) ≫ changeArrow stable f V := by
  apply arrow_ext
  · change (changeArrow stable f U).hom.base ≫ (along stable Y d).hom.base =
      (along stable X ((change f.hom.base).map d)).hom.base ≫ (changeArrow stable f V).hom.base
    rw [changeArrow_base, along_base, along_base, changeArrow_base]
    exact (change_map_isPullback f.hom.base d).w
  · rw [Category.assoc, along_arrow, changeArrow_arrow, Category.assoc, changeArrow_arrow,
      ← Category.assoc, along_arrow]

/-- 定理D.8 の `changeArrow` の恒等則。étale 制限に閉じた試験圏において、
恒等射に沿う引き戻しを `changeId` の第一射影で同定する。 -/
theorem changeArrow_id :
    changeArrow stable (𝟙 Y) U = along stable Y ((changeId Y.obj.base).hom.app U) := by
  apply arrow_ext
  · rw [changeArrow_base, along_base]
    rfl
  · rw [changeArrow_arrow, Category.comp_id]
    exact (along_arrow stable Y ((changeId Y.obj.base).hom.app U)).symm

/-- 定理D.8 の `changeArrow` の合成則。任意の二段の試験射に対し、
二段の引き戻しと一段の引き戻しを `changeComp` の標準同型で結ぶ。 -/
theorem changeArrow_comp {Z : P.FullSubcategory} (g : Y ⟶ Z) (V : Z.obj.base.Etale) :
    along stable X ((changeComp f.hom.base g.hom.base).hom.app V) ≫
      changeArrow stable f ((change g.hom.base).obj V) ≫ changeArrow stable g V =
    changeArrow stable (f ≫ g) V := by
  apply arrow_ext
  · change (along stable X ((changeComp f.hom.base g.hom.base).hom.app V)).hom.base ≫
        (changeArrow stable f ((change g.hom.base).obj V)).hom.base ≫
        (changeArrow stable g V).hom.base = _
    rw [along_base, changeArrow_base, changeArrow_base, changeArrow_base]
    exact changeComp_fst_fst f.hom.base g.hom.base V
  · rw [Category.assoc, Category.assoc, changeArrow_arrow, ← Category.assoc (changeArrow _ _ _),
      changeArrow_arrow, Category.assoc, ← Category.assoc, changeArrow_arrow]
    exact congrArg (· ≫ f ≫ g)
      (along_arrow stable X ((changeComp f.hom.base g.hom.base).hom.app V))

end SHIGURE.Diagnostic.Tests
