import Formal.SHIGURE.Part5.Diagnostics.BlockMono

/-!
# 定理16.6　三項のホモロジーの計算

## Implementation notes

同じ核の商を垂直部分、退化部分、各局所ファイバーに適用する。Mathlib の三項と整数次数のホモロジーへの同型は標準の商表示を使う。
-/

open CategoryTheory Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module ℚ X] [Module ℚ Y] [Module ℚ Z]
  (f : X →ₗ[ℚ] Y) (g : Y →ₗ[ℚ] Z) (h : g.comp f = 0)

/-- 定理16.6 の三項の最初の射を次の射の核に制限する。 -/
abbrev toClosed : X →ₗ[ℚ] LinearMap.ker g :=
  f.codRestrict _ fun x => LinearMap.congr_fun h x

/-- 定理16.6 の中央の核を直前の微分の像で割ったもの。 -/
abbrev Middle := (LinearMap.ker g) ⧸ LinearMap.range (toClosed f g h)

/-- 定理16.6 の閉元の類。 -/
abbrev cls : LinearMap.ker g →ₗ[ℚ] Middle f g h :=
  (LinearMap.range (toClosed f g h)).mkQ

/-- 定理16.6 の各類は閉元から得られる。 -/
theorem cls_surjective : Function.Surjective (cls f g h) := Submodule.mkQ_surjective _

/-- 定理16.6 の閉元が零類を与えるための原像による条件。 -/
theorem cls_zero (y : LinearMap.ker g) :
    cls f g h y = 0 ↔ ∃ x, f x = y.val := by
  rw [show cls f g h y = Submodule.Quotient.mk y from rfl, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,congrArg Subtype.val hx⟩,
    fun ⟨x,hx⟩ => ⟨x,Subtype.ext hx⟩⟩

/-- 定理16.6 の二つの閉元が同じ類になる条件。 -/
theorem cls_eq (y z : LinearMap.ker g) :
    cls f g h y = cls f g h z ↔ ∃ x, f x = y.val - z.val := by
  rw [← sub_eq_zero, ← map_sub, cls_zero]
  rfl

/-- 定理16.6 の三項を整数次数のチェインとして読んだ一次ホモロジーの商表示。 -/
def downEquiv :
    (Down.chains (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (ModuleCat.hom_ext h))).homology 1 ≃ₗ[ℚ] Middle f g h :=
  let S := ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (ModuleCat.hom_ext h)
  ((Down.chains S).homologyIsoSc' 2 1 0 ((ComplexShape.down ℤ).prev_eq' rfl)
    ((ComplexShape.down ℤ).next_eq' rfl) ≪≫
      ((Down.chains S).sc' 2 1 0).moduleCatHomologyIso).toLinearEquiv

end SHIGURE.Diagnostic.Image
