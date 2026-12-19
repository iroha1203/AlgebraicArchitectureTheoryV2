import Formal.SHIGURE.Part5.Geometry.EtaleChangePoint
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# 補題D.1　左 Kan 拡張と幾何点の茎

## Implementation notes

基底変更後の近傍がすべて元の近傍から来るとは限らない。そこで近傍の圏の
終性を仮定せず、茎から任意の対象への射を、持ち上げの集合を添字とする
積への自然変換で表示する。この表示で左 Kan 拡張の普遍性を使うと、単位と
`mapPresheafFiber` の合成そのものが同型だと分かる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u w
namespace SHIGURE.SmallEtale

section
variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A : Type*} [Category* A] [HasColimitsOfSize.{w,w} A] [HasProducts.{w} A]
  (Φ : GrothendieckTopology.Point.{w} J)

/-- 補題D.1 の茎の比較の準備。茎からの射を、各持ち上げに対応する成分を持つ
積への自然変換と同定する。積と余極限は加群の圏で既存の構成から得る。 -/
def presheafFiberHomEquiv (F : Cᵒᵖ ⥤ A) (T : A) :
    (Φ.presheafFiber.obj F ⟶ T) ≃ (F ⟶ Φ.fiber.op ⋙ piConst.obj T) where
  toFun f :=
    { app := fun X ↦ Pi.lift fun x ↦ Φ.toPresheafFiber X.unop x F ≫ f
      naturality := by
        intro X Y g
        apply Pi.hom_ext
        intro y
        simp only [Category.assoc, Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op,
          piConst_obj_map, Pi.map'_comp_π, Category.comp_id, Pi.lift_π]
        exact Φ.toPresheafFiber_w_assoc g.unop y F f }
  invFun a := Φ.presheafFiberDesc (P := F)
    (fun X x ↦ a.app (op X) ≫ Pi.π _ x) (by
      intro X Y g x
      rw [a.naturality_assoc]
      simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op,
        piConst_obj_map, Pi.map'_comp_π, Category.comp_id])
  left_inv f := by
    apply Φ.presheafFiber_hom_ext
    intro X x
    simp only [GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc, Pi.lift_π]
  right_inv a := by
    refine NatTrans.ext (funext fun X ↦ ?_)
    apply Pi.hom_ext
    intro x
    simp only [Pi.lift_π, GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]

/-- 補題D.1 の茎からの射の表示を、指定した持ち上げで評価する公式。 -/
theorem presheafFiberHomEquiv_app_π (F : Cᵒᵖ ⥤ A) (T : A)
    (f : Φ.presheafFiber.obj F ⟶ T) (X : C) (x : Φ.fiber.obj X) :
    (presheafFiberHomEquiv Φ F T f).app (op X) ≫ Pi.π _ x =
      Φ.toPresheafFiber X x F ≫ f :=
  Pi.lift_π _ _

variable (G : C ⥤ D) (Ψ : GrothendieckTopology.Point.{w} K)
  (e : Φ.fiber ≅ G ⋙ Ψ.fiber) {F : Cᵒᵖ ⥤ A} {F' : Dᵒᵖ ⥤ A}
  (η : F ⟶ G.op ⋙ F') [F'.IsLeftKanExtension η]

/-- 補題D.1 の逆像の茎を層化前に比較する。点の同型は `changeLifts` の逆向き、
左 Kan 拡張の仮定は `Functor.lanUnit` に対する既存の instance で解消する。 -/
theorem isIso_mapPresheafFiber_of_isLeftKanExtension :
    IsIso (Φ.presheafFiber.map η ≫ (mapPresheafFiber G Φ Ψ e.hom).app F') := by
  apply isIso_of_coyoneda_map_bijective
  intro T
  let E := (presheafFiberHomEquiv Ψ F' T).trans
    ((F'.homEquivOfIsLeftKanExtension η (Ψ.fiber.op ⋙ piConst.obj T)).trans
      (Functor.isoWhiskerRight (NatIso.op e) (piConst.obj T)).homToEquiv)
  suffices h : ∀ f : Ψ.presheafFiber.obj F' ⟶ T,
      presheafFiberHomEquiv Φ F T
        ((Φ.presheafFiber.map η ≫ (mapPresheafFiber G Φ Ψ e.hom).app F') ≫ f) = E f by
    have heq : (fun f : Ψ.presheafFiber.obj F' ⟶ T ↦
        (Φ.presheafFiber.map η ≫ (mapPresheafFiber G Φ Ψ e.hom).app F') ≫ f) =
        E.trans (presheafFiberHomEquiv Φ F T).symm :=
      funext fun f ↦ (presheafFiberHomEquiv Φ F T).eq_symm_apply.mpr (h f)
    rw [heq]
    exact Equiv.bijective _
  intro f
  refine NatTrans.ext (funext fun X ↦ ?_)
  apply Pi.hom_ext
  intro x
  change _ = ((η.app X ≫ (presheafFiberHomEquiv Ψ F' T f).app (G.op.obj X)) ≫
    (piConst.obj T).map (e.hom.app X.unop).op) ≫ Pi.π _ x
  simp only [Category.assoc, piConst_obj_map, Quiver.Hom.unop_op, Pi.map'_comp_π,
    Category.comp_id, Functor.op_obj, unop_op]
  refine (presheafFiberHomEquiv_app_π Φ F T _ X.unop x).trans ?_
  refine (Φ.toPresheafFiber_naturality_assoc η X.unop x _).trans ?_
  apply congrArg (η.app X ≫ ·)
  rw [← Category.assoc, toPresheafFiber_mapPresheafFiber]
  exact (presheafFiberHomEquiv_app_π Ψ F' T f (G.obj X.unop) (e.hom.app X.unop x)).symm

end

variable {B B' : Scheme.{u}} (g : B' ⟶ B) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (x' : Spec (.of Ω) ⟶ B') {Λ : Type*} [Ring Λ]

/-- 補題D.1 の基底射に沿う前層の左 Kan 拡張の茎。近傍の持ち上げの同型
`changeLifts` により、任意の加群値前層で標準比較射が同型になる。 -/
theorem isIso_changePresheafFiber_lanUnit (F : B.Etaleᵒᵖ ⥤ ModuleCat.{u+1} Λ) :
    IsIso ((point (x' ≫ g)).presheafFiber.map ((change g).op.lanUnit.app F) ≫
      (changePresheafFiber g x').app ((change g).op.lan.obj F)) :=
  isIso_mapPresheafFiber_of_isLeftKanExtension (point (x' ≫ g)) (change g) (point x')
    (changeLifts g x').symm (F' := (change g).op.lan.obj F) ((change g).op.lanUnit.app F)

end SHIGURE.SmallEtale
