import Formal.SHIGURE.Part5.Geometry.EtaleCompareComp

/-!
# 定理D.8　小 étale site の恒等基底変更と補題D.6 の比較射

## Implementation notes

恒等射に沿う近傍の引き戻しはファイバー積である。その第一射影を順像の自然同型に
移し、左随伴の一意性で逆像の恒等同型を得る。茎での可逆性だけでは比較射を特定
できないので、二つの射影で近傍上の射を照合し、切断の引き戻しとして一致を示す。
有限性はこの計算に不要で、補題D.6 の任意の係数環と任意の構造射で成立する。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.SmallEtale
attribute [local instance] hasSheafifyModule

section

variable {C : Type*} [Category* C] {F G : C ⥤ C} (a : F ⊣ G) (e : G ≅ 𝟭 C)

/-- 定理D.8 の恒等則で用いる左随伴の一意性。随伴と右随伴の同型は
`inverseAdj` と `forwardId` から得る。 -/
def leftId : F ≅ 𝟭 C :=
  (a.ofNatIsoRight e).leftAdjointUniq Adjunction.id

/-- 定理D.8 で `leftId` の成分を順像側で判定する API。
補題D.6 の比較射に対する仮定は `compareAdj_id` と `homEquiv_compare` で示す。 -/
theorem leftId_eq {X : C} (p : F.obj X ⟶ X) (h : a.homEquiv X X p = e.inv.app X) :
    p = (leftId a e).hom.app X := by
  let d := a.ofNatIsoRight e
  apply (d.homEquiv X X).injective
  refine Eq.trans ?_ (Adjunction.homEquiv_leftAdjointUniq_hom_app d Adjunction.id X).symm
  dsimp only [d, Adjunction.ofNatIsoRight]
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change a.homEquiv X X p ≫ e.hom.app X = 𝟙 X
  rw [h]
  exact e.inv_hom_id_app X

end

variable (B : Scheme.{u}) (Λ : Type u) [Ring Λ]

/-- 定理D.8 の任意の試験スキームで、恒等射による近傍の引き戻しを第一射影で戻す。
射影の可逆性は `change_isPullback` から従う。 -/
def changeId : change (𝟙 B) ≅ 𝟭 B.Etale :=
  NatIso.ofComponents (fun U ↦
    haveI := IsPullback.isIso_fst_of_isIso (g := 𝟙 B) (change_isPullback (𝟙 B) U)
    MorphismProperty.Over.isoMk (asIso (changeFst (𝟙 B) U))
      ((change_isPullback (𝟙 B) U).w.trans (Category.comp_id _))) (by
        intro U V f
        apply MorphismProperty.Over.Hom.ext
        exact (change_map_isPullback (𝟙 B) f).w.symm)

/-- 定理D.8 の順像の恒等同型。補題D.6 の係数環について `changeId` を層に移す。 -/
def forwardId : forward (𝟙 B) Λ ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' (changeId B) _ _

/-- 定理D.8 の任意の試験スキームと補題D.6 の係数環での逆像の恒等同型。
逆像の存在は `hasSheafifyModule` と左 Kan 拡張から従う。 -/
def backwardId : backward (𝟙 B) Λ ≅ 𝟭 _ :=
  leftId (inverseAdj (𝟙 B) Λ) (forwardId B Λ)

variable {B} {Z : Scheme.{u}} (p : Z ⟶ B)

/-- 定理D.8 の恒等則のための `compareAbove` の計算。任意の構造射に対し、
恒等正方形の比較は近傍の第一射影を構造射に沿って引き戻した射である。 -/
theorem compareAbove_id (U : B.Etale) :
    compareAbove (IsPullback.of_id_fst (f := p)) U =
      ((Scheme.Etale.forget Z).map ((change p).map ((changeId B).hom.app U))).left := by
  apply (change_isPullback p U).hom_ext
  · rw [compareAbove_fst]
    exact (change_map_isPullback p ((changeId B).hom.app U)).w
  · rw [compareAbove_snd]
    exact (Category.comp_id _).trans
      (Over.w ((Scheme.Etale.forget Z).map ((change p).map ((changeId B).hom.app U)))).symm

/-- 定理D.8 の恒等則を切断で表す API。補題D.6 の任意の係数環で、構造射の
恒等正方形の比較は順像の恒等同型の逆射に随伴する。 -/
theorem compareAdj_id :
    compareAdj (IsPullback.of_id_fst (f := p)) Λ = (forwardId B Λ).inv.app (direct p Λ) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s ↦ LocallyConstant.ext fun z ↦ ?_
  let t : LocallyConstant (above p U.unop) (ULift.{u+1} Λ) := s
  exact congrArg (fun a ↦ t a)
    (congrArg (fun a : above p ((change (𝟙 B)).obj U.unop) ⟶ above p U.unop ↦ a z)
      (compareAbove_id p U.unop))

/-- 定理D.8 の層での恒等則。補題D.6 の基底変更射を恒等正方形に適用すると、
任意の構造射・診断係数環について逆像の標準恒等同型の成分を得る。 -/
theorem compare_id :
    compare (IsPullback.of_id_fst (f := p)) Λ = (backwardId B Λ).hom.app (direct p Λ) := by
  apply leftId_eq (inverseAdj (𝟙 B) Λ) (forwardId B Λ)
  rw [inverseAdj, homEquiv_compare, compareAdj_id]

end SHIGURE.SmallEtale
