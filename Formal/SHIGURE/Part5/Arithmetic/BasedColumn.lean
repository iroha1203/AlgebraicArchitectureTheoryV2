import Formal.SHIGURE.Part5.Arithmetic.BasedTest
import Formal.SHIGURE.Part5.Arithmetic.BasedTorsion
import Formal.SHIGURE.Part5.Arithmetic.ResidueColumn

/-!
# 定理C.5 末尾の例　法が 2 で H¹ が無ねじれの複体

## Implementation notes

指定された列行列を次数 0 から 1 への微分に取り、次数 2 を階数 0 の自由加群にする。
余核だけの計算では定義16.1 のコホモロジーとの対応が残るので、各類を閉元で表し、
補題C.4 の整数倍の消滅判定を列の像の飽和性に結び付ける。
-/

open Matrix CategoryTheory
noncomputable section
namespace SHIGURE.IntegerRegulator.Example
open SHIGURE.Diagnostic

/-- 定理C.5 末尾の列と零写像から作る短複体。後続の微分が零なので合成も零になる。 -/
def columnRow : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom column.mulVecLin)
    (0 : ModuleCat.of ℤ (Fin 2 → ℤ) ⟶ ModuleCat.of ℤ (Fin 0 → ℤ)) (by simp)

/-- 定理C.5 末尾の二項を定義16.1 の整数次数へ零延長した複体。 -/
abbrev columnComplex := Three.complex columnRow

/-- 定理C.5 末尾の例の計算補題。付録 C.5 の整数基底に標準基底を選ぶと指定の列を得る。 -/
theorem matrix_column :
    differential columnComplex 1 (Pi.basisFun ℤ (Fin 1)) (Pi.basisFun ℤ (Fin 2)) = column := by
  ext i j
  rw [differential_apply]
  change ((columnComplex.d 0 1).hom (Pi.basisFun ℤ (Fin 1) j)) i = _
  rw [Three.d_zero]
  change (column *ᵥ Pi.basisFun ℤ (Fin 1) j) i = _
  simp [Pi.basisFun_apply, Matrix.mulVec, dotProduct, Subsingleton.elim j (0 : Fin 1)]

/-- 定理C.5 末尾の例。標準基底での法は 2 であり、同じ複体の H¹ は
列の像の飽和性により無ねじれである。追加の仮定はない。 -/
theorem column_modulus_and_isTorsionFree :
    modulus (differential columnComplex 1 (Pi.basisFun ℤ (Fin 1)) (Pi.basisFun ℤ (Fin 2))) = 2 ∧
      Module.IsTorsionFree ℤ (columnComplex.homology 1) := by
  rw [matrix_column, modulus_column, Submodule.isTorsionFree_iff_torsion_eq_bot]
  refine ⟨rfl, eq_bot_iff.mpr ?_⟩
  intro t ht
  obtain ⟨z, rfl⟩ := classOf_surjective columnComplex 1 t
  obtain ⟨m, hm⟩ := ht
  have hz := (int_smul_eq_zsmul (columnComplex.homology 1).isModule m.val
    (classOf columnComplex 1 z)).symm.trans hm
  let a := Pi.basisFun ℤ (Fin 1)
  let b := Pi.basisFun ℤ (Fin 2)
  rw [smul_class_zero_iff_matrix columnComplex 1 a b, matrix_column] at hz
  rw [Submodule.mem_bot, class_zero_iff_matrix columnComplex 1 a b, matrix_column]
  exact column_range_saturated (nonZeroDivisors.coe_ne_zero m) hz

end SHIGURE.IntegerRegulator.Example
