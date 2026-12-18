import Formal.SHIGURE.Part5.Transport.GlobalFrame
import Formal.SHIGURE.Part4.Ariadne.StrongLiftBijective

/-!
# 定理14.5　値全体の同定を含む持ち上げ

## Implementation notes

元の実現の標準同型で値表示を引き戻し、底側では同じ標準射の値写像を合成する。
同型の共役を使うので、後続射に関して追加の可逆性や分離条件を必要としない。
-/

open CategoryTheory
universe u v w z j h c d
noncomputable section
namespace SHIGURE.Transport.Exact.Framed

variable {E : Type v} [Category.{w} E] {J : Type j} [Category.{h} J]
  {C : Type c} [Category.{d} C] {V : Type u} [Category.{z} V]
  {p : E ⥤ J} {H : E ⥤ C} {O : J ⥤ C} {R : C ⥤ V}
  {t : H ⋙ R ≅ (p ⋙ O) ⋙ R} (X : Framed p H O R t) {Y : E} (i : X.obj ≅ Y)

/-- 選んだ同型のもとで値表示を更新し、もとのテストでの表示も得る。 -/
def reframe : Framed p H O R t where
  obj := Y
  frame := H.mapIso i.symm ≪≫ X.frame ≪≫ (p ⋙ O).mapIso i
  agrees := by
    change R.map (H.map i.inv ≫ X.frame.hom ≫ O.map (p.map i.hom)) = _
    rw [R.map_comp,R.map_comp,X.agrees]
    change (H ⋙ R).map i.inv ≫ t.hom.app X.obj ≫ ((p ⋙ O) ⋙ R).map i.hom = _
    rw [← t.hom.naturality, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      i.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp]

/-- 標準射と逆射は同じ実現射で値の可換式も満たす。 -/
def standard : X ≅ X.reframe i where
  hom := ⟨i.hom,by
    change H.map i.hom ≫ H.map i.inv ≫ X.frame.hom ≫ O.map (p.map i.hom) = _
    rw [← Category.assoc,← H.map_comp,i.hom_inv_id,H.map_id,Category.id_comp]⟩
  inv := ⟨i.inv,by
    change _ = (H.map i.inv ≫ X.frame.hom ≫ O.map (p.map i.hom)) ≫ O.map (p.map i.inv)
    rw [Category.assoc,Category.assoc,← O.map_comp,← p.map_comp,i.hom_inv_id,
      p.map_id,O.map_id,Category.comp_id]⟩
  hom_inv_id := Hom.ext i.hom_inv_id
  inv_hom_id := Hom.ext i.inv_hom_id

variable (t) {a b : J} {e : a ≅ b}

/-- 元の標準再添字づけ、または座標選択を伴う持ち上げを値付きの圏に移す。 -/
def lift (F : FiberLift p e) : FiberLift (projection t) e := by
  let U (Z : (projection t).Fiber a) : p.Fiber a := ⟨Z.val.obj,Z.property⟩
  refine {
    obj := fun Z => ⟨Z.val.reframe (F.iso (U Z)),(F.obj (U Z)).property⟩
    iso := fun Z => Z.val.standard (F.iso (U Z))
    over := ?_ }
  intro Z
  letI := F.over (U Z)
  exact IsHomLift.of_commsq _ _ _ Z.property (F.obj (U Z)).property
    (IsHomLift.commSq p e.hom (F.iso (U Z)).hom).w

/-- どちらの座標を使っても任意の後続射に対する前合成は全単射。 -/
theorem bijective (F : FiberLift p e) (Z : (projection t).Fiber a) (W : Framed p H O R t)
    (v : (projection t).obj ((lift t F).obj Z).val ⟶ (projection t).obj W) :
    Function.Bijective (Ariadne.precompLift (projection t) ((lift t F).iso Z).hom (Z := W) v) :=
  (Ariadne.strong_iff _ _).mp (Ariadne.Strong.iso _ _) W v

end SHIGURE.Transport.Exact.Framed
