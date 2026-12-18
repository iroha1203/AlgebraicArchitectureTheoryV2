import Formal.SHIGURE.Part5.Transport.TensorMixedModel
import Formal.SHIGURE.Part5.Transport.TensorStage
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing

/-!
# 定理14.2　混合項の実現と有理化

## Implementation notes

入力の二つの位置を明示して原始グラフから値を計算する。正しい値と誤った値を
同じ入力で区別し、係数変更後のグラフの一意性にも同じ翻訳を渡す。
-/

open scoped TensorProduct nonZeroDivisors
noncomputable section
namespace SHIGURE.Transport.TensorClause.Mixed
open TensorRealization TensorDomainStructure

/-- 二つの入力の位置を分ける。 -/
def unpack : InputTensor ℤ carriers [0,2] ≃ₗ[ℤ]
    (InputTensor ℤ carriers [0] ⊗[ℤ] InputTensor ℤ carriers [2]) :=
  (renamedArgumentsEquiv (S := source) model.toTensorStructure names.onSort
    (source.partialArity ()).inputs).trans (combine 0).symm

/-- 任意の入力について、グラフの出力が合成の値であることを示す。 -/
theorem mixed_iff (x : InputTensor ℤ carriers [0,2]) (w : ℤ) :
    (x,w) ∈ (translation.graph ()).eval model ↔
      multiply.eval model.toTensorStructure
        (TensorProduct.map (single 0).toLinearMap LinearMap.id (unpack x)) = w := by
  change (unpack x,w) ∈ mixed.eval model ↔ _
  rw [mixed, Constraint.eval, parallel_graph]
  constructor
  · rintro ⟨_, ⟨t,rfl⟩, he⟩
    have ht : t = unpack x := congrArg Prod.fst he
    subst t
    exact congrArg Prod.snd he
  · intro h
    exact ⟨_, ⟨unpack x,rfl⟩, Prod.ext rfl h⟩

/-- 全ての線形結合について値が一意に決まる。 -/
theorem unique (p : source.Partial) :
    Function.Injective (project ((translation.graph p).eval model)) := by
  rintro ⟨⟨x,w⟩,hw⟩ ⟨⟨x',w'⟩,hw'⟩ (e : x = x')
  subst x'
  exact Subtype.ext (Prod.ext rfl (((mixed_iff x w).mp hw).symm.trans ((mixed_iff x w').mp hw')))

/-- 入力を整数の対で与えたときの計算。 -/
theorem product_iff (x z w : ℤ) :
    (unpack.symm ((single 0).symm x ⊗ₜ[ℤ] (single 2).symm z),w) ∈
      (translation.graph ()).eval model ↔ x * z = w := by
  rw [mixed_iff, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.id_apply,
    multiply_apply, LinearEquiv.apply_symm_apply]

/-- 同じ純テンソルで正しい値 1 と誤った値 0 を判別する。 -/
theorem graph_test :
    let x := unpack.symm ((single 0).symm 1 ⊗ₜ[ℤ] (single 2).symm 1)
    (x,(1 : ℤ)) ∈ (translation.graph ()).eval model ∧
      (x,(0 : ℤ)) ∉ (translation.graph ()).eval model :=
  ⟨(product_iff 1 1 1).mpr (one_mul _), fun h => one_ne_zero
    ((one_mul (1 : ℤ)).symm.trans ((product_iff 1 1 0).mp h))⟩

/-- この混合項を有理化した後もグラフは各入力で高々一つの値を持つ。 -/
theorem rational :
    ∃ c : Stage translation model ℚ, ∀ p, Function.Injective (project
      (((translation.change (algebraMap ℤ ℚ)).graph p).eval c.model)) := by
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ ℤ⁰
  let c : Stage translation model ℚ := Stage.of_flat _ _
  exact ⟨c, c.unique unique⟩

end SHIGURE.Transport.TensorClause.Mixed
