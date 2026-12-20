import Formal.SHIGURE.Part5.Spectral.TestCoverage

/-!
# 定理D.8・16.32　小 étale site への制限と整合族

## Implementation notes

試験射の基底は任意のスキーム射なので、二つの制限の共通の始域をそのまま
小 étale site の対象にはできない。そこで小 site のファイバー積をスキームに
忘却し、基底で得た因数分解を Cartesian 性で試験対象の圏に持ち上げる。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u w
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  (Y : P.FullSubcategory)

/-- 定理D.8 の `localSite` の補題。試験の étale 制限への二射が近傍上で一致すれば、
小 site のファイバー積への射を経由する。試験対象には étale 制限で閉じる条件を使う。 -/
private theorem exists_localSite_lift {U V W : Y.obj.base.Etale} {X : P.FullSubcategory}
    (g : V ⟶ U) (h : W ⟶ U) (p : X ⟶ restrict stable Y V) (q : X ⟶ restrict stable Y W)
    (e : p ≫ along stable Y g = q ≫ along stable Y h) :
    ∃ r : X ⟶ restrict stable Y (pullback g h),
      r ≫ along stable Y (pullback.fst g h) = p ∧
      r ≫ along stable Y (pullback.snd g h) = q := by
  have eb : p.hom.base ≫ g.left = q.hom.base ≫ h.left := by
    rw [← along_base stable Y g, ← along_base stable Y h]
    exact congrArg (fun f : X ⟶ restrict stable Y U => f.hom.base) e
  have ea : p ≫ arrow stable Y V = q ≫ arrow stable Y W := by
    simpa only [Category.assoc, along_arrow] using e =≫ arrow stable Y U
  have sq : IsPullback (pullback.fst g h).left (pullback.snd g h).left g.left h.left :=
    (IsPullback.of_hasPullback g h).map
      (MorphismProperty.Over.forget @Etale ⊤ Y.obj.base ⋙ Over.forget _)
  obtain ⟨k, hk, hk'⟩ := sq.exists_lift p.hom.base q.hom.base eb
  have w : (p ≫ arrow stable Y V).hom.base = k ≫ (overBase (pullback g h)).hom := by
    change p.hom.base ≫ (overBase V).hom = _
    rw [← hk, Category.assoc]
    exact k ≫= (pullback.fst g h).w
  refine ⟨factor stable _ _ w, ?_, ?_⟩
  · apply arrow_ext
    · change (factor stable _ _ w).hom.base ≫ (along stable Y _).hom.base = _
      rw [factor_base, along_base, hk]
    · rw [Category.assoc, along_arrow, factor_arrow]
  · apply arrow_ext
    · change (factor stable _ _ w).hom.base ≫ (along stable Y _).hom.base = _
      rw [factor_base, along_base, hk']
    · rw [Category.assoc, along_arrow, factor_arrow, ea]

/-- 定理D.8・16.32 の `localSite` の連続性に使う整合族の保存。
試験対象の étale 制限に関する閉性のもと、整合性をファイバー積から引き戻す。 -/
theorem localSite_compatiblePreserving :
    CompatiblePreserving.{w} (topology stable) (localSite stable Y) where
  compatible F {_ _ _} hx {_ _ _} p q {g h} hg hh e := by
    obtain ⟨r, hp, hq⟩ := exists_localSite_lift stable Y g h p q e
    rw [← hp, ← hq, op_comp, op_comp, Functor.map_comp, Functor.map_comp,
      types_comp_apply, types_comp_apply]
    exact congrArg (F.val.map r.op) (hx _ _ hg hh (pullback.condition (f := g) (g := h)))

end SHIGURE.Diagnostic.Tests
