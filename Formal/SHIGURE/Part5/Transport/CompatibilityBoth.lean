import Mathlib.CategoryTheory.EqToHom
import Formal.SHIGURE.Part5.Transport.CompatibilitySides

/-!
# 構成14.10c　任意の固定同定を含む図式の復元

## Implementation notes

同定の両側だけを用い、固定部分に無い辺には可換性を課さない。
-/

open CategoryTheory
universe v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported
variable {K : Type v} [Category.{w} K] {A : Type*} [Category A]
variable {X Y : K ⥤ A} (α : X ≅ Y)

/-- 各側での頂点の像。 -/
def atSide (X Y : K ⥤ A) (p : K × Bool) : A :=
  if p.2 then Y.obj p.1 else X.obj p.1

/-- 左側を基準とした各頂点の表示。 -/
def place (p : K × Bool) : X.obj p.1 ≅ atSide X Y p := by
  rcases p with ⟨i, _ | _⟩
  · exact Iso.refl _
  · exact α.app i

/-- 両側の図式と与えられた同定を、一つの意味図式として表す。 -/
def both : Sides K ⥤ A where
  obj p := atSide X Y p
  map {p q} f := (place α p).inv ≫ X.map f.hom ≫ (place α q).hom
  map_id p := by
    change (place α p).inv ≫ X.map (𝟙 _) ≫ (place α p).hom = _
    rw [X.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp {p q r} f g := by
    rw [InducedCategory.comp_hom, X.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- 左側は対象・辺とも元の図式に一致する。 -/
theorem both_left : side false ⋙ both α = X := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  change 𝟙 _ ≫ X.map f ≫ 𝟙 _ = eqToHom _ ≫ X.map f ≫ eqToHom _
  rfl

/-- 右側は同定の自然性により元の固定先に一致する。 -/
theorem both_right : side true ⋙ both α = Y := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  change α.inv.app i ≫ X.map f ≫ α.hom.app j = 𝟙 _ ≫ Y.map f ≫ 𝟙 _
  rw [α.hom.naturality, Iso.inv_hom_id_app_assoc, Category.id_comp, Category.comp_id]

/-- 両側を揃えて読むと指定した自然同型そのものになる。 -/
theorem both_across : across (both α) =
    eqToIso (both_left α) ≪≫ α ≪≫ (eqToIso (both_right α)).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext i
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
    eqToHom_app]
  change 𝟙 _ ≫ X.map (𝟙 i) ≫ α.hom.app i = 𝟙 _ ≫ α.hom.app i ≫ 𝟙 _
  simp only [X.map_id, Category.id_comp, Category.comp_id]

end SHIGURE.Transport.Constraint.Compatibility.Supported
