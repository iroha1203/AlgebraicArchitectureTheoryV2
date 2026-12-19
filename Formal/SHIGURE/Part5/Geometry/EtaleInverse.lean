import Formal.SHIGURE.Part5.Geometry.EtaleKan
import Formal.SHIGURE.Part5.Geometry.EtaleConstant
import Mathlib.CategoryTheory.Sites.Pullback

/-!
# 補題D.1　逆像層の幾何点での茎

## Implementation notes

後続の基底変更射は逆像と順像の随伴で定まるので、茎の比較にも mathlib の
`sheafAdjunctionContinuous` の単位を使う。左 Kan 拡張と層化による逆像の表示は
可逆性を示す段階で用い、二つの左随伴を結ぶ同型が単位を保つことを確認する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u v w t
namespace SHIGURE.SmallEtale

section
variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A : Type*} [Category.{t} A]
  (G : C ⥤ D) [Functor.IsContinuous.{t} G J K]
  [∀ F : Cᵒᵖ ⥤ A, G.op.HasLeftKanExtension F] [HasWeakSheafify K A]

/-- 補題D.1 の逆像の単位は、左随伴の一意性による同型を通じて、
左 Kan 拡張と層化の単位の合成になる。二つの構成は小 site の加群層で使う。 -/
theorem sheafPullback_unit_val (F : Sheaf J A) :
    ((G.sheafAdjunctionContinuous A J K).unit.app F).val ≫
      Functor.whiskerLeft G.op
        ((Functor.sheafPullbackConstruction.sheafPullbackIso G A J K).hom.app F).val =
    G.op.lanUnit.app F.val ≫ Functor.whiskerLeft G.op (toSheafify K (G.op.lan.obj F.val)) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (G.sheafAdjunctionContinuous A J K)
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G A J K) F
  refine (congrArg (sheafToPresheaf J A).map h).trans ?_
  simp only [Functor.sheafPullbackConstruction.sheafAdjunctionContinuous,
    Adjunction.map_restrictFullyFaithful_unit_app, Adjunction.comp_unit_app,
    Functor.lanAdjunction_unit, sheafificationAdjunction_unit_app,
    Iso.refl_hom, NatTrans.id_app]
  let R := sheafToPresheaf K A ⋙ (Functor.whiskeringLeft _ _ A).obj G.op
  let U := (presheafToSheaf K A).obj (G.op.lan.obj F.val)
  change (G.op.lanUnit.app F.val ≫ Functor.whiskerLeft G.op
    (toSheafify K (G.op.lan.obj F.val))) ≫ R.map (𝟙 U) ≫ 𝟙 (R.obj U) = _
  rw [R.map_id, Category.comp_id]
  exact Category.comp_id _

variable (Φ : GrothendieckTopology.Point.{w} J) (Ψ : GrothendieckTopology.Point.{w} K)
  (e : Φ.fiber ≅ G ⋙ Ψ.fiber) [HasColimitsOfSize.{w,w} A]

omit [Functor.IsContinuous.{t} G J K] [∀ F : Cᵒᵖ ⥤ A, G.op.HasLeftKanExtension F]
  [HasWeakSheafify K A] in
/-- 補題D.1 の茎への比較を後合成したときの自然性。点の対応は
`changeLifts` の逆向きで与えられる。 -/
theorem mapPresheafFiber_postcomp {F : Cᵒᵖ ⥤ A} {P Q : Dᵒᵖ ⥤ A}
    (a : F ⟶ G.op ⋙ P) (b : P ⟶ Q) :
    (Φ.presheafFiber.map a ≫ (mapPresheafFiber G Φ Ψ e.hom).app P) ≫
      Ψ.presheafFiber.map b =
    Φ.presheafFiber.map (a ≫ Functor.whiskerLeft G.op b) ≫
      (mapPresheafFiber G Φ Ψ e.hom).app Q := by
  rw [Category.assoc, ← (mapPresheafFiber G Φ Ψ e.hom).naturality b, Functor.map_comp,
    Category.assoc]
  rfl

/-- 補題D.1 の逆像の茎への比較射。随伴の単位と持ち上げの対応を合成するため、
前層の茎の比較射の自然性が層の射にも引き継がれる。 -/
def sheafPullbackFiberMap :
    Φ.sheafFiber ⟶ G.sheafPullback A J K ⋙ Ψ.sheafFiber where
  app F := Φ.presheafFiber.map ((G.sheafAdjunctionContinuous A J K).unit.app F).val ≫
    (mapPresheafFiber G Φ Ψ e.hom).app ((G.sheafPullback A J K).obj F).val
  naturality F H f := by
    let η := (G.sheafAdjunctionContinuous A J K).unit
    let k := (G.sheafPullback A J K).map f
    have h : f.val ≫ (η.app H).val =
        (η.app F).val ≫ Functor.whiskerLeft G.op k.val :=
      congrArg (sheafToPresheaf J A).map (η.naturality f)
    refine Eq.trans ?_ (mapPresheafFiber_postcomp G Φ Ψ e (η.app F).val k.val).symm
    change Φ.presheafFiber.map f.val ≫ Φ.presheafFiber.map (η.app H).val ≫ _ = _
    rw [← Category.assoc, ← Functor.map_comp, h]

variable [HasProducts.{w} A]

/-- 補題D.1 の逆像層の茎の比較射は可逆。小 étale site の場合、層化が茎を保つ
ことは `moduleWEqualsLocallyBijective` と忘却関手の filtered 余極限保存から従う。 -/
theorem isIso_sheafPullback_unit (F : Sheaf J A)
    [IsIso (Ψ.presheafFiber.map (toSheafify K (G.op.lan.obj F.val)))] :
    IsIso (Φ.presheafFiber.map ((G.sheafAdjunctionContinuous A J K).unit.app F).val ≫
      (mapPresheafFiber G Φ Ψ e.hom).app ((G.sheafPullback A J K).obj F).val) := by
  let s := (Functor.sheafPullbackConstruction.sheafPullbackIso G A J K).hom.app F
  apply (isIso_comp_right_iff _ (Ψ.sheafFiber.map s)).mp
  have H := mapPresheafFiber_postcomp G Φ Ψ e
    ((G.sheafAdjunctionContinuous A J K).unit.app F).val s.val
  dsimp only [s] at H
  rw [sheafPullback_unit_val] at H
  have h := H.trans (mapPresheafFiber_postcomp G Φ Ψ e
    (G.op.lanUnit.app F.val) (toSheafify K (G.op.lan.obj F.val))).symm
  haveI := isIso_mapPresheafFiber_of_isLeftKanExtension Φ G Ψ e
    (F' := G.op.lan.obj F.val) (G.op.lanUnit.app F.val)
  exact (congrArg IsIso h).mpr (by infer_instance)

end

attribute [local instance] hasSheafifyModule moduleWEqualsLocallyBijective
  forget_preservesFilteredColimits

variable {B B' : Scheme.{u}} (g : B' ⟶ B) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (x' : Spec (.of Ω) ⟶ B') {Λ : Type v} [Ring Λ]

/-- 補題D.1 の逆像の単位と茎の比較の合成は任意の幾何点で同型になる。
層化は `hasSheafifyModule`、点の同型は `changeLifts` により得る。 -/
theorem isIso_change_unit (F : Sheaf B.smallEtaleTopology (ModuleCat.{max (u+1) v} Λ)) :
    IsIso ((point (x' ≫ g)).presheafFiber.map (((change g).sheafAdjunctionContinuous
      (ModuleCat.{max (u+1) v} Λ) B.smallEtaleTopology B'.smallEtaleTopology).unit.app F).val ≫
      (mapPresheafFiber (change g) (point (x' ≫ g)) (point x') (changeLifts g x').inv).app
        (((change g).sheafPullback (ModuleCat.{max (u+1) v} Λ)
          B.smallEtaleTopology B'.smallEtaleTopology).obj F).val) := by
  letI : PreservesFilteredColimitsOfSize.{u+1,u+1}
      (forget (ModuleCat.{max (u+1) v} Λ)) := preservesFilteredColimitsOfSize_shrink _
  letI : HasLimitsOfSize.{u+1,u+1} (ModuleCat.{max (u+1) v} Λ) :=
    ModuleCat.hasLimitsOfSize.{u+1, u+1, max (u+1) v, v}
  exact isIso_sheafPullback_unit (change g) (point (x' ≫ g)) (point x') (changeLifts g x').symm F

/-- 補題D.1 の幾何点における逆像の茎の自然同型。基底射も係数環も任意で、
分離閉体は小 étale site の点を作るために使う。 -/
def inverseFiberIso :
    (point (x' ≫ g)).sheafFiber ≅
      (change g).sheafPullback (ModuleCat.{max (u+1) v} Λ)
        B.smallEtaleTopology B'.smallEtaleTopology ⋙ (point x').sheafFiber := by
  let c := sheafPullbackFiberMap (A := ModuleCat.{max (u+1) v} Λ)
    (change g) (point (x' ≫ g)) (point x') (changeLifts g x').symm
  haveI : ∀ F, IsIso (c.app F) := fun F ↦ isIso_change_unit g x' F
  haveI : IsIso c := NatIso.isIso_of_isIso_app c
  exact asIso c

/-- 補題D.1 の任意の加群層における茎の同型の成分を、随伴の単位と
近傍の持ち上げの同型に分解する。 -/
theorem inverseFiberIso_hom_app
    (F : Sheaf B.smallEtaleTopology (ModuleCat.{max (u+1) v} Λ)) :
    (inverseFiberIso g x').hom.app F =
      (point (x' ≫ g)).presheafFiber.map (((change g).sheafAdjunctionContinuous
        (ModuleCat.{max (u+1) v} Λ) B.smallEtaleTopology B'.smallEtaleTopology).unit.app F).val ≫
      (mapPresheafFiber (change g) (point (x' ≫ g)) (point x') (changeLifts g x').inv).app
        (((change g).sheafPullback (ModuleCat.{max (u+1) v} Λ)
          B.smallEtaleTopology B'.smallEtaleTopology).obj F).val := rfl

/-- 補題D.1 の基底変更射を茎で計算するための公式。逆像層からの射を随伴で
順像への射に戻せば、元の点での茎と持ち上げの対応だけで計算できる。 -/
theorem inverseFiberIso_hom_app_comp
    {F : Sheaf B.smallEtaleTopology (ModuleCat.{max (u+1) v} Λ)}
    {H : Sheaf B'.smallEtaleTopology (ModuleCat.{max (u+1) v} Λ)}
    (f : ((change g).sheafPullback (ModuleCat.{max (u+1) v} Λ)
      B.smallEtaleTopology B'.smallEtaleTopology).obj F ⟶ H) :
    (inverseFiberIso g x').hom.app F ≫ (point x').sheafFiber.map f =
      (point (x' ≫ g)).presheafFiber.map
        (((change g).sheafAdjunctionContinuous (ModuleCat.{max (u+1) v} Λ)
          B.smallEtaleTopology B'.smallEtaleTopology).homEquiv F H f).val ≫
      (mapPresheafFiber (change g) (point (x' ≫ g)) (point x') (changeLifts g x').inv).app H.val := by
  rw [Adjunction.homEquiv_unit]
  exact mapPresheafFiber_postcomp (change g) (point (x' ≫ g)) (point x') (changeLifts g x').symm
    (((change g).sheafAdjunctionContinuous (ModuleCat.{max (u+1) v} Λ)
      B.smallEtaleTopology B'.smallEtaleTopology).unit.app F).val f.val

/-- 補題D.1 の逆像の茎の同型は、随伴の単位で切断を引き戻してから
指定した幾何点で芽を取る計算と一致する。 -/
theorem toPresheafFiber_inverseFiberIso_hom
    (F : Sheaf B.smallEtaleTopology (ModuleCat.{max (u+1) v} Λ))
    (U : B.Etale) (z : (lifts (x' ≫ g)).obj U) :
    (point (x' ≫ g)).toPresheafFiber U z F.val ≫ (inverseFiberIso g x').hom.app F =
      (((change g).sheafAdjunctionContinuous (ModuleCat.{max (u+1) v} Λ)
        B.smallEtaleTopology B'.smallEtaleTopology).unit.app F).val.app (op U) ≫
      (point x').toPresheafFiber ((change g).obj U) ((changeLifts g x').inv.app U z)
        (((change g).sheafPullback (ModuleCat.{max (u+1) v} Λ)
          B.smallEtaleTopology B'.smallEtaleTopology).obj F).val := by
  let η := (((change g).sheafAdjunctionContinuous (ModuleCat.{max (u+1) v} Λ)
    B.smallEtaleTopology B'.smallEtaleTopology).unit.app F).val
  let P := (((change g).sheafPullback (ModuleCat.{max (u+1) v} Λ)
    B.smallEtaleTopology B'.smallEtaleTopology).obj F).val
  let c := mapPresheafFiber (change g) (point (x' ≫ g)) (point x') (changeLifts g x').inv
    (A := ModuleCat.{max (u+1) v} Λ)
  refine ((point (x' ≫ g)).toPresheafFiber_naturality_assoc η U z (c.app P)).trans ?_
  exact congrArg (η.app (op U) ≫ ·) (toPresheafFiber_mapPresheafFiber
    (change g) (point (x' ≫ g)) (point x') (changeLifts g x').inv P U z)

end SHIGURE.SmallEtale
