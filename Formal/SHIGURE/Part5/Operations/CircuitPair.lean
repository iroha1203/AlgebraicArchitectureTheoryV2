import Formal.SHIGURE.Part5.Operations.PrimitiveInjective
import Formal.SHIGURE.Part5.Operations.PrimitiveTest

/-!
# 例16.14　同じラベルを持つ二操作の整数座標

## Implementation notes

例16.14 の `p, p'` を `((), false), ((), true)` の順に取る。
`equalData` ではラベルが一つなので、ラベル基底を使うと両操作を区別できない。
構成16.12 の空関係による商から `extend` で二つの整数座標を取り出し、
整数回の作用の和を逆写像に使う。これにより診断の読取射も同じ座標で計算できる。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Operation.Circuit

local notation "R₂" => (fun (_ _ : Unit × Bool) => False)

/-- 例16.14 の係数同型。二操作と空関係は本文の指定であり、
構成16.12 の商の生成性は `moves_ext` から得る。 -/
def pairEquiv : Moves R₂ ≃ₗ[ℤ] ℤ × ℤ := by
  let f := extend R₂ (fun p => if p.2 then ((0, 1) : ℤ × ℤ) else (1, 0))
    (fun _ _ h => h.elim)
  let g := (LinearMap.fst ℤ ℤ ℤ).smulRight (step R₂ ((), false)) +
    (LinearMap.snd ℤ ℤ ℤ).smulRight (step R₂ ((), true))
  have hp : f (step R₂ ((), false)) = (1, 0) := extend_step R₂ _ _ _
  have hq : f (step R₂ ((), true)) = (0, 1) := extend_step R₂ _ _ _
  refine LinearEquiv.ofLinear f g ?_ ?_
  · refine LinearMap.ext fun x => ?_
    change f (x.1 • step R₂ ((), false) + x.2 • step R₂ ((), true)) = x
    rw [map_add, map_smul, map_smul, hp, hq]
    ext <;> simp
  · refine moves_ext R₂ fun p => ?_
    change g (f (step R₂ p)) = step R₂ p
    rcases p with ⟨⟨⟩, _ | _⟩ <;> simp [hp, hq, g]

/-- 例16.14 の `pairEquiv` の計算式。空関係での第一の操作の座標。 -/
theorem pairEquiv_step_false : pairEquiv (step R₂ ((), false)) = (1, 0) := by
  rw [pairEquiv, LinearEquiv.ofLinear_apply, extend_step]
  rfl

/-- 例16.14 の `pairEquiv` の計算式。空関係での第二の操作の座標。 -/
theorem pairEquiv_step_true : pairEquiv (step R₂ ((), true)) = (0, 1) := by
  rw [pairEquiv, LinearEquiv.ofLinear_apply, extend_step]
  rfl

/-- 例16.14 の `pairEquiv` の逆変換。任意の整数対を二つの原始操作で実現する。 -/
theorem pairEquiv_symm_apply (x : ℤ × ℤ) :
    pairEquiv.symm x = x.1 • step R₂ ((), false) + x.2 • step R₂ ((), true) := by
  rw [pairEquiv, LinearEquiv.ofLinear_symm_apply]
  rfl

/-- 例16.14 の同一ラベルへの読取値は二座標の和。ラベル保存は `empty_preserves` による。 -/
theorem readout_pairEquiv_symm (x : ℤ × ℤ) :
    readout equalData R₂ empty_preserves (pairEquiv.symm x)
      (label equalData ((), false)) = x.1 + x.2 := by
  have h : label equalData ((), false) = label equalData ((), true) := rfl
  rw [pairEquiv_symm_apply, map_add, map_smul, map_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, readout_step, readout_step, if_pos rfl, if_pos h]
  simp

/-- 例16.14 で三角形の一辺に置く差の座標。二つの生成元の計算式から従う。 -/
theorem pairEquiv_difference :
    pairEquiv (step R₂ ((), false) - step R₂ ((), true)) = (1, -1) := by
  rw [map_sub, pairEquiv_step_false, pairEquiv_step_true]
  ext <;> simp

/-- 例16.14 の空関係での差は第一座標で非零。三角形の実際の閉路和に用いる。 -/
theorem pair_difference_ne_zero : step R₂ ((), false) - step R₂ ((), true) ≠ 0 := by
  intro h
  have e := pairEquiv_difference
  rw [h, map_zero] at e
  exact zero_ne_one (congrArg Prod.fst e)

end SHIGURE.Diagnostic.Operation.Circuit
