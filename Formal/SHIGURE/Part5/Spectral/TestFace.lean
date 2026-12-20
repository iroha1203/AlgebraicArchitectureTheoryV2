import Formal.SHIGURE.Part5.Spectral.TestAbove
import Formal.SHIGURE.Part5.Geometry.EtaleRestrict

/-!
# 構成D.7・定理D.8・16.32　試験圏での面に沿う制限

## Implementation notes

面に伴う支持の包含は、各試験対象で根多項式の整除を与える。ここでは整除から得る
根スキームの埋め込みに沿って局所定数関数を制限する。幾何点での値の比較だけでは
根スキームの射の一致を判定できないため、小 étale site 上の制限との比較は
引き戻しの両射影で行う。モニック性は有限性に使う条件で、ここでは不要である。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (p : ∀ Y : P.FullSubcategory, Polynomial Γ(Y.obj.base, ⊤))
  (hp : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), (p Y).map f.hom.base.appTop.hom = p X)
  (q : ∀ Y : P.FullSubcategory, Polynomial Γ(Y.obj.base, ⊤))
  (hq : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), (q Y).map f.hom.base.appTop.hom = q X)
  (d : ∀ Y, q Y ∣ p Y)
  (r : ∀ Y : P.FullSubcategory, Polynomial Γ(Y.obj.base, ⊤))
  (hr : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), (r Y).map f.hom.base.appTop.hom = r X)
  (e : ∀ Y, r Y ∣ q Y)
  (Λ : Type u) [Ring Λ]

/-- 定理D.8 の面の埋め込みと任意の試験射の両立。原始式の係数の自然性
`hp`, `hq` と構成D.7 の支持の包含から来る整除 `d` を使う。 -/
theorem embed_move {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    RootFamily.embed X.obj.base.toSpecΓ (d X) ≫ (roots p hp).map f =
      (roots q hq).map f ≫ RootFamily.embed Y.obj.base.toSpecΓ (d Y) :=
  RootFamily.embed_transition _ _ (Scheme.toSpecΓ_naturality f.hom.base).symm
    (hp f) (hq f) (d Y) (d X)

/-- 構成D.7 の制限を定理D.8 の試験圏上で与える前層射。
面ごとの整除 `d` が定める埋め込みを用い、任意の診断係数環で前合成する。 -/
def face : sections p hp Λ ⟶ sections q hq Λ where
  app Y := ModuleCat.ofHom (LocallyConstant.comapₗ Λ
    ⟨RootFamily.embed Y.unop.obj.base.toSpecΓ (d Y.unop),
      (RootFamily.embed Y.unop.obj.base.toSpecΓ (d Y.unop)).continuous⟩)
  naturality X Y f := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
    let t : LocallyConstant ((roots p hp).obj X.unop) (ULift.{u+1} Λ) := s
    exact congrArg (fun k : (roots q hq).obj Y.unop ⟶ (roots p hp).obj X.unop => t (k z))
      (embed_move p hp q hq d f.unop)

/-- 構成D.7 の `face` の試験対象における計算式。整除 `d Y` の埋め込みで評価する。 -/
theorem face_app (Y : P.FullSubcategory) :
    (face p hp q hq d Λ).app (op Y) = ModuleCat.ofHom (LocallyConstant.comapₗ Λ
      ⟨RootFamily.embed Y.obj.base.toSpecΓ (d Y),
        (RootFamily.embed Y.obj.base.toSpecΓ (d Y)).continuous⟩) := rfl

/-- 構成D.7 の同じ支持どうしの制限。整除の反射性から `face` の恒等則を得る。 -/
theorem face_id :
    face p hp p hp (fun Y => dvd_refl (p Y)) Λ = 𝟙 (sections p hp Λ) := by
  apply NatTrans.ext
  funext Y
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
  let t : LocallyConstant ((roots p hp).obj Y.unop) (ULift.{u+1} Λ) := s
  exact congrArg (fun k : (roots p hp).obj Y.unop ⟶ (roots p hp).obj Y.unop => t (k z))
    (RootFamily.embed_refl Y.unop.obj.base.toSpecΓ (p Y.unop))

/-- 構成D.7 の二段の制限。二つの支持の包含から得る整除 `d`, `e` の推移性と
根スキームの埋め込みの合成則により、`face` は一段の制限に一致する。 -/
theorem face_comp :
    face p hp q hq d Λ ≫ face q hq r hr e Λ =
      face p hp r hr (fun Y => (e Y).trans (d Y)) Λ := by
  apply NatTrans.ext
  funext Y
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
  let t : LocallyConstant ((roots p hp).obj Y.unop) (ULift.{u+1} Λ) := s
  exact congrArg (fun k : (roots r hr).obj Y.unop ⟶ (roots p hp).obj Y.unop => t (k z))
    (RootFamily.embed_comp Y.unop.obj.base.toSpecΓ (d Y.unop) (e Y.unop))

/-- 定理D.8 の `aboveIso` と構成D.7 の面の制限との両立。
試験対象の étale 制限に対する閉性 `stable` により近傍でも同じ整除 `d` を使える。
この等式で `face` を小 site の順像の制限に移す。 -/
theorem aboveIso_inv_embed
    (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
      P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
    (Y : P.FullSubcategory) (U : Y.obj.base.Etale) :
    (aboveIso q hq stable Y U).inv ≫
        RootFamily.embed (restrict stable Y U).obj.base.toSpecΓ (d (restrict stable Y U)) =
      restrictionAbove (display p Y) (display q Y) (RootFamily.embed Y.obj.base.toSpecΓ (d Y))
        (RootFamily.embed_display _ (d Y)) U ≫ (aboveIso p hp stable Y U).inv := by
  apply (roots_isPullback p hp (arrow stable Y U)).flip.hom_ext
  · rw [Category.assoc, RootFamily.embed_display, aboveIso_inv_fst,
      Category.assoc, aboveIso_inv_fst, restrictionAbove_fst]
  · rw [Category.assoc, embed_move p hp q hq d, ← Category.assoc, aboveIso_inv_snd,
      Category.assoc, aboveIso_inv_snd, restrictionAbove_snd]

end SHIGURE.Diagnostic.Tests
