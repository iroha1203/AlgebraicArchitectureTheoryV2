import Formal.SHIGURE.Part5.Geometry.EtaleContinuous

/-!
# 補題D.1　幾何点の持ち上げと基底変更

## Implementation notes

補題D.1 の比較射を茎で調べるため、近傍そのものの圏の対応を仮定せず、
各近傍への幾何点の持ち上げをファイバー積の普遍性で対応させる。
異なる site 上の点の間で比較するので、同一 site の点の射に限定される
`Point.Hom.presheafFiber` の代わりに `Point.presheafFiberDesc` を使う。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u w
namespace SHIGURE.SmallEtale

variable {B B' : Scheme.{u}} (g : B' ⟶ B) {Ω : Type u} [Field Ω] (x' : Spec (.of Ω) ⟶ B')

/-- 補題D.1 の近傍への持ち上げは、スキームの射として一致すれば等しい。 -/
theorem arrow_injective (x : Spec (.of Ω) ⟶ B) {U : B.Etale} :
    Function.Injective (arrow x (U := U)) := by
  intro y z h
  exact ULift.ext _ _ (Over.OverMorphism.ext h)

/-- 補題D.1 の任意の基底射と幾何点に対する持ち上げの同型。射影と
ファイバー積の普遍性だけを用いるため、ここでは体の代数閉性は不要。 -/
def changeLifts : change g ⋙ lifts x' ≅ lifts (x' ≫ g) := by
  refine NatIso.ofComponents (fun U ↦
    { hom := fun y ↦ liftTo (x' ≫ g) U (arrow x' y ≫ changeFst g U) ?_
      inv := fun z ↦ liftTo x' ((change g).obj U)
        ((change_isPullback g U).lift (arrow (x' ≫ g) z) x' (arrow_comp _ z)) ?_
      hom_inv_id := ?_
      inv_hom_id := ?_ }) ?_
  · rw [Category.assoc, (change_isPullback g U).w, ← Category.assoc, arrow_comp]
  · exact (change_isPullback g U).lift_snd _ _ _
  · funext y
    apply arrow_injective x' (U := (change g).obj U)
    apply (change_isPullback g U).hom_ext
    · exact (change_isPullback g U).lift_fst _ _ _
    · exact ((change_isPullback g U).lift_snd _ _ _).trans (arrow_comp x' y).symm
  · funext z
    apply arrow_injective (x' ≫ g) (U := U)
    exact (change_isPullback g U).lift_fst _ _ _
  · intro U V f
    funext y
    apply arrow_injective (x' ≫ g) (U := V)
    exact (Category.assoc _ _ _).trans
      (((congrArg (arrow x' y ≫ ·) (change_map_isPullback g f).w.symm)).trans
        (Category.assoc _ _ _).symm)

/-- 補題D.1 の基底変更で持ち上げを元の近傍へ戻す写像は第一射影との合成。 -/
theorem arrow_changeLifts_hom (U : B.Etale) (y : (lifts x').obj ((change g).obj U)) :
    arrow (x' ≫ g) ((changeLifts g x').hom.app U y) = arrow x' y ≫ changeFst g U := rfl

/-- 補題D.1 の逆方向は指定した幾何点を第二射影とする一意な持ち上げ。 -/
theorem arrow_changeLifts_inv (U : B.Etale) (z : (lifts (x' ≫ g)).obj U) :
    arrow x' ((changeLifts g x').inv.app U z) =
      (change_isPullback g U).lift (arrow (x' ≫ g) z) x' (arrow_comp _ z) := rfl

section
variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (G : C ⥤ D) (Φ : GrothendieckTopology.Point.{w} J) (Ψ : GrothendieckTopology.Point.{w} K)
  (e : Φ.fiber ⟶ G ⋙ Ψ.fiber) {A : Type*} [Category* A] [HasColimitsOfSize.{w,w} A]

/-- 補題D.1 の茎の比較のための余極限の射。近傍上の点の対応 `e` は
`changeLifts` の逆射、余極限は加群の圏の既存の instance から得られる。 -/
def mapPresheafFiber :
    (Functor.whiskeringLeft _ _ A).obj G.op ⋙ Φ.presheafFiber ⟶ Ψ.presheafFiber where
  app P := Φ.presheafFiberDesc (P := G.op ⋙ P)
    (fun X x ↦ Ψ.toPresheafFiber (G.obj X) (e.app X x) P) (by
      intro X Y f x
      exact (Ψ.toPresheafFiber_w (G.map f) (e.app X x) P).trans
        (congrArg (fun y ↦ Ψ.toPresheafFiber (G.obj Y) y P)
          (congrFun (e.naturality f) x).symm))
  naturality P Q a := by
    apply Φ.presheafFiber_hom_ext (P := G.op ⋙ P)
    intro X x
    dsimp only [Functor.comp_map]
    simp only [Φ.toPresheafFiber_naturality_assoc,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc_assoc, Ψ.toPresheafFiber_naturality]
    rfl

/-- 補題D.1 の茎の比較を個々の近傍の切断に制限すると、点の対応に沿う茎の射に戻る。 -/
theorem toPresheafFiber_mapPresheafFiber (P : Dᵒᵖ ⥤ A) (X : C) (x : Φ.fiber.obj X) :
    Φ.toPresheafFiber X x (G.op ⋙ P) ≫ (mapPresheafFiber G Φ Ψ e).app P =
      Ψ.toPresheafFiber (G.obj X) (e.app X x) P := by
  simp only [mapPresheafFiber, GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]

end

variable [IsSepClosed Ω] {Λ : Type*} [Ring Λ]

/-- 補題D.1 の任意の基底射と幾何点に対する前層の茎の比較射。
分離閉性は小 étale site の点の構成に用いる。 -/
def changePresheafFiber :
    (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} Λ)).obj (change g).op ⋙
      (point (x' ≫ g)).presheafFiber ⟶ (point x').presheafFiber :=
  mapPresheafFiber (change g) (point (x' ≫ g)) (point x') (changeLifts g x').inv

/-- 補題D.1 の幾何点において、比較射は持ち上げに沿う切断の茎と可換。 -/
theorem germ_changePresheafFiber (P : B'.Etaleᵒᵖ ⥤ ModuleCat.{u+1} Λ)
    (U : B.Etale) (z : (lifts (x' ≫ g)).obj U) :
    germ (x' ≫ g) ((change g).op ⋙ P) U z ≫ (changePresheafFiber g x').app P =
      germ x' P ((change g).obj U) ((changeLifts g x').inv.app U z) :=
  toPresheafFiber_mapPresheafFiber (change g) (point (x' ≫ g)) (point x')
    (changeLifts g x').inv P U z

end SHIGURE.SmallEtale
