import Formal.SHIGURE.Part5.Transport.MixedTensor
import Formal.SHIGURE.Part5.Transport.ScalarConstant

/-!
# 命題14.6c　有理数の係数と混合比較

## Implementation notes

整数から有理数への係数拡張と定数を保つ解釈を組み合わせる。引き戻したモデル上では
単位の左逆が余単位から得られる。これを使って葉の剰余類の非零性を確認する。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

namespace Example

/-- 第7章の定数を保つ自己解釈。 -/
def same := SemanticChanges.TensorTheory.Interpretation.identity Constant.integers

/-- 有理数の実現を混合右随伴で読み戻した整数上のモデル。 -/
abbrev source := (right same Constant.allowed Constant.rational).obj Constant.original

/-- 右随伴を通したモデル上では、混合単位は元を区別する。 -/
theorem injective :
    Function.Injective (((mixed same Constant.allowed Constant.rational).unit.app
      source).hom.onSort false) := by
  let a := mixed same Constant.allowed Constant.rational
  let h := (right same Constant.allowed Constant.rational).map (a.counit.app Constant.original)
  have r : a.unit.app source ≫ h = 𝟙 _ := a.right_triangle_components Constant.original
  have l : Function.LeftInverse (h.hom.onSort false) ((a.unit.app source).hom.onSort false) :=
    fun x => congrArg (fun f : source ⟶ source => f.hom.onSort false x) r
  exact l.injective

/-- 生成元の 1 に係数 1 を付ける操作は混合単位を与える。 -/
theorem unit_one :
    ((mixed same Constant.allowed Constant.rational).unit.app source).hom.onSort false (1 : ℚ) =
      (1 : ℚ) ⊗ₜ[ℤ] Relative.image same source false (1 : ℚ) := by
  simp only [mixed_eq]
  rw [Adjunction.comp_unit_app]
  rfl

/-- 係数 1 のついた葉は消えない。 -/
theorem nonzero : (1 : ℚ) ⊗ₜ[ℤ] Relative.image same source false (1 : ℚ) ≠ 0 := by
  intro h
  have eq := unit_one.trans h
  exact (one_ne_zero : (1 : ℚ) ≠ 0) (injective (eq.trans (map_zero _).symm))

/-- 混合比較で係数を零に置き換えると元の結果と異なる。 -/
theorem distinguish :
    let f := ((delta same Constant.allowed Constant.allowed Constant.rational).hom.app source).hom.onSort false
    f ((1 : ℚ) ⊗ₜ[ℤ] Relative.image same source false (1 : ℚ)) ≠
      f ((0 : ℚ) ⊗ₜ[ℤ] Relative.image same source false (1 : ℚ)) := by
  intro f h
  let g := ((delta same Constant.allowed Constant.allowed Constant.rational).inv.app source).hom.onSort false
  have l : Function.LeftInverse g f := fun x =>
    congrArg (fun φ => φ.hom.onSort false x)
      ((delta same Constant.allowed Constant.allowed Constant.rational).hom_inv_id_app source)
  exact nonzero ((l.injective h).trans (TensorProduct.zero_tmul _ _))

end Example
end SHIGURE.Transport.Multilinear.Mixed
