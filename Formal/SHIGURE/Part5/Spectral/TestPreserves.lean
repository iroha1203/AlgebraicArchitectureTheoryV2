import Formal.SHIGURE.Part5.Spectral.TestCoverage

/-!
# 定理D.8・16.32　試験対象上の小 étale site からの被覆の保存

## Implementation notes

被覆篩の各点で射を一つ選ぶと、基底の点と同じ宇宙で標準被覆を添字付けられる。
像の篩にこの標準被覆が含まれることは、標準射が関手の像を経由することから従う。
因数分解の逆射を構成する必要はなく、ファイバーが亜群であるという仮定も使わない。
-/

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (stable : ∀ (T : P.FullSubcategory) (U : T.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift T.obj.fiber (overBase U).hom))
  (T : P.FullSubcategory)

/-- 定理D.8 の制限関手の API 補題。基底上で指定した因数分解を、
標準射の Cartesian 性により試験対象の圏での因数分解に持ち上げる。 -/
theorem exists_factor_localSite_map {U V : T.obj.base.Etale} (d : V ⟶ U)
    {Z : P.FullSubcategory} (p : Z ⟶ restrict stable T U) (g : Z.obj.base ⟶ V.left)
    (h : p.hom.base = g ≫ d.left) :
    ∃ q : Z ⟶ restrict stable T V, p = q ≫ (localSite stable T).map d := by
  have e : (p ≫ arrow stable T U).hom.base = g ≫ (overBase V).hom := by
    change p.hom.base ≫ U.hom = g ≫ V.hom
    rw [h, Category.assoc, show d.left ≫ U.hom = V.hom from d.w]
  refine ⟨factor stable _ _ e, ?_⟩
  rw [localSite_map]
  apply arrow_ext
  · change p.hom.base = (factor stable _ _ e).hom.base ≫ (along stable T d).hom.base
    rw [factor_base, along_base, h]
  · rw [Category.assoc, along_arrow, factor_arrow]

/-- 定理D.8・16.32 の降下に使う制限関手の被覆保存。試験対象が étale 前合成で
閉じる条件は滑らかな試験射に由来し、被覆の全射性は小 étale 位相から得る。 -/
theorem localSite_coverPreserving :
    CoverPreserving T.obj.base.smallEtaleTopology (topology stable) (localSite stable T) where
  cover_preserve {U S} hS := by
    unfold Scheme.smallEtaleTopology at hS
    rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology] at hS
    have covers := (Scheme.mem_toGrothendieck_smallPretopology (P := @Etale) (Q := @Etale)
      (S := T.obj.base) U S).mp hS
    choose V d y hd he hy using covers
    let D (x : U.left) : (restrict stable T U).obj.base.Etale :=
      MorphismProperty.Over.mk ⊤ (d x).left (he x)
    have hD : ∀ x : (restrict stable T U).obj.base, ∃ i z, (overBase (D i)).hom z = x :=
      fun x => ⟨x, y x, hy x⟩
    refine (coverage stable).mem_toGrothendieck_sieves_of_superset ?_
      (family_mem stable _ D hD)
    rintro Z p ⟨x⟩
    obtain ⟨q, eq⟩ := exists_factor_localSite_map stable T (d x)
      (arrow stable _ (D x)) (𝟙 (V x).left) (Category.id_comp (d x).left).symm
    exact ⟨V x, d x, q, hd x, eq⟩

end SHIGURE.Diagnostic.Tests
