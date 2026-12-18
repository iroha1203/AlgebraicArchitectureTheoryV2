import Formal.SHIGURE.Part3.SemanticChanges.FiberDataIsoConjugation
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# 構成14.4・定理14.5　完全な輸送によるファイバー間の随伴同値

## Implementation notes

射影のファイバーには mathlib の `Functor.Fiber` を使う。標準射が底の同型の上に
あることを `IsHomLift` で記録し、その可換式から第3部の `conjugateFiberMaps` を適用する。
これによりファイバー内の非可逆な射にも本文の共役を適用できる。

順逆の座標は独立に選べるので、対象の往復が等しいとは仮定しない。両方向の標準射を
合成して単位と余単位の成分を作る。任意の準逆を選ぶ方法では、指定した逆向きの
名前替えとこれらの成分がそのまま得られるとは限らない。
-/

open CategoryTheory
open SHIGURE.SemanticChanges.NativeFixedReduct

universe u v w z

noncomputable section
namespace SHIGURE.Transport.Exact

variable {E : Type u} {B : Type v} [Category.{w} E] [Category.{z} B]

/-- 構成14.4 の輸送先と標準同型の族。各対象の上で座標を個別に指定する。 -/
structure FiberLift (p : E ⥤ B) {a b : B} (e : a ≅ b) where
  /-- 輸送先のファイバーの対象。 -/
  obj : p.Fiber a → p.Fiber b
  /-- 全体圏での標準同型。 -/
  iso : ∀ X : p.Fiber a, X.val ≅ (obj X).val
  /-- 標準射の底射は指定された完全対応。 -/
  over : ∀ X, p.IsHomLift e.hom (iso X).hom

namespace FiberLift

variable {p : E ⥤ B} {a b : B} {e : a ≅ b} (F : FiberLift p e)

/-- 構成14.4 の逆の座標変換は底の逆射を持ち上げる。 -/
theorem over_inv (X : p.Fiber a) : p.IsHomLift e.inv (F.iso X).inv := by
  letI := F.over X
  exact IsHomLift.inv_lift_inv p e (F.iso X)

/-- 第3部の共役関手に渡す、標準同型と射影の可換式。 -/
private def liftData (X : p.Fiber a) :
    Σ Y : p.Fiber b, {i : X.val ≅ Y.val //
      p.map i.hom ≫ eqToHom Y.property = eqToHom X.property ≫ e.hom} := by
  letI := F.over X
  exact ⟨F.obj X, F.iso X, (IsHomLift.commSq p e.hom (F.iso X).hom).w⟩

/-- 構成14.4 の共役による順像関手。逆対応の持ち上げにも同じ構成を使う。 -/
def functor : p.Fiber a ⥤ p.Fiber b :=
  conjugateFiberMaps p e F.liftData

/-- 構成14.4 の共役関手の対象は指定した輸送先。 -/
theorem functor_obj (X : p.Fiber a) : F.functor.obj X = F.obj X := rfl

/-- 構成14.4 の射に対する共役の式を全体圏で読む。 -/
theorem functor_map_val {X Y : p.Fiber a} (f : X ⟶ Y) :
    (F.functor.map f).val = (F.iso X).inv ≫ f.val ≫ (F.iso Y).hom := rfl

/-- 構成14.4 の標準射の族は、ファイバーから全体圏への関手間の自然同型をなす。 -/
def inclusionIso :
    Functor.Fiber.fiberInclusion ≅ F.functor ⋙ Functor.Fiber.fiberInclusion :=
  conjugateFiberInclusion p e F.liftData

/-- 構成14.4 の標準自然同型の成分を指定の持ち上げに戻す。 -/
theorem inclusionIso_hom_app (X : p.Fiber a) :
    F.inclusionIso.hom.app X = (F.iso X).hom := rfl

/-- 定理14.5 の往復と構成14.4 の座標比較に共通の計算。
互いに逆な底射を持ち上げる二つの同型の合成は、ファイバー内の同型になる。 -/
private def verticalComposite (d : a ≅ b) {X Z : p.Fiber a} {Y : p.Fiber b}
    (i : X.val ≅ Y.val) (j : Y.val ≅ Z.val)
    (hi : p.IsHomLift d.hom i.hom) (hj : p.IsHomLift d.inv j.hom) : X ≅ Z := by
  letI := hi
  letI := hj
  letI h : p.IsHomLift (𝟙 a) (i ≪≫ j).hom := by
    simpa only [d.hom_inv_id] using IsHomLift.comp p d.hom d.inv i.hom j.hom
  exact {
    hom := ⟨(i ≪≫ j).hom, h⟩
    inv := ⟨(i ≪≫ j).inv, IsHomLift.lift_id_inv p a (i ≪≫ j)⟩
    hom_inv_id := Subtype.ext (i ≪≫ j).hom_inv_id
    inv_hom_id := Subtype.ext (i ≪≫ j).inv_hom_id }

/-- 構成14.4 で同じ完全対応に二通りの座標を選んだときの自然同型。 -/
def compareIso (H : FiberLift p e) : F.functor ≅ H.functor :=
  NatIso.ofComponents (fun X =>
    verticalComposite e.symm (X := F.obj X) (Y := X) (Z := H.obj X)
      (F.iso X).symm (H.iso X) (F.over_inv X) (H.over X)) (by
    intro X Y f
    apply Subtype.ext
    change ((F.iso X).inv ≫ f.val ≫ (F.iso Y).hom) ≫ (F.iso Y).inv ≫ (H.iso Y).hom =
      ((F.iso X).inv ≫ (H.iso X).hom) ≫ (H.iso X).inv ≫ f.val ≫ (H.iso Y).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc])

/-- 構成14.4 の比較の成分は最初の座標を戻してから二番目の座標を取る。 -/
theorem compareIso_hom_app_val (H : FiberLift p e) (X : p.Fiber a) :
    ((F.compareIso H).hom.app X).val = (F.iso X).inv ≫ (H.iso X).hom := rfl

variable (G : FiberLift p e.symm)

/-- 定理14.5 の単位同型。逆向きにもこの構成を用い、その逆を余単位にする。 -/
def roundTripIso : 𝟭 (p.Fiber a) ≅ F.functor ⋙ G.functor :=
  NatIso.ofComponents (fun X =>
    verticalComposite e (X := X) (Y := F.obj X) (Z := G.obj (F.obj X))
      (F.iso X) (G.iso (F.obj X)) (F.over X) (G.over (F.obj X))) (by
    intro X Y f
    apply Subtype.ext
    change f.val ≫ (F.iso Y).hom ≫ (G.iso (F.obj Y)).hom =
      ((F.iso X).hom ≫ (G.iso (F.obj X)).hom) ≫ (G.iso (F.obj X)).inv ≫
        ((F.iso X).inv ≫ f.val ≫ (F.iso Y).hom) ≫ (G.iso (F.obj Y)).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc])

/-- 定理14.5 の随伴同値。指定した両関手に対して三角恒等式を共役の式から示す。 -/
def equivalence : p.Fiber a ≌ p.Fiber b where
  functor := F.functor
  inverse := G.functor
  unitIso := F.roundTripIso G
  counitIso := (G.roundTripIso F).symm
  functor_unitIso_comp X := by
    apply Subtype.ext
    change ((F.iso X).inv ≫ ((F.iso X).hom ≫ (G.iso (F.obj X)).hom) ≫
        (F.iso (G.obj (F.obj X))).hom) ≫
      (F.iso (G.obj (F.obj X))).inv ≫ (G.iso (F.obj X)).inv = 𝟙 _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

/-- 定理14.5 の単位の成分は往路と復路の標準射の合成。 -/
theorem equivalence_unit_app_val (X : p.Fiber a) :
    ((F.equivalence G).unit.app X).val = (F.iso X).hom ≫ (G.iso (F.obj X)).hom := rfl

/-- 定理14.5 の余単位の成分は逆順に取った標準射の合成の逆。 -/
theorem equivalence_counit_app_val (Y : p.Fiber b) :
    ((F.equivalence G).counit.app Y).val = (F.iso (G.obj Y)).inv ≫ (G.iso Y).inv := rfl

end FiberLift
end SHIGURE.Transport.Exact
