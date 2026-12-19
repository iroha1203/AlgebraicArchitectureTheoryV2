import Formal.SHIGURE.Part5.Transport.ConstraintLedgerFixed
import Mathlib.Data.ZMod.Basic

/-!
# 構成14.10c　台帳の条件の保存と非反映

## Implementation notes

更新係数だけを変えた二つの整数上の台帳を同じ剰余環へ移す。
-/

noncomputable section
namespace SHIGURE.Transport.Constraint.Ledger

/-- 構成14.10c の保存の例。整数上の圧縮係数 3 の解を標数 2 で実際に評価する。 -/
theorem modTwo_preserves :
    evaluation (mapConditional (Int.castRingHom (ZMod 2))
      ⟨split (0 : ℤ) 3, rfl⟩).val = (0, 1) := by
  rw [evaluation_mapConditional]
  exact Prod.ext rfl (show Int.castRingHom (ZMod 2) (3 : ℤ) = 1 by decide)

/-- 構成14.10c の反映の失敗。更新係数 2 は整数上で非零だが標数 2 で消える。 -/
theorem modTwo_not_reflects :
    evaluation (split (2 : ℤ) 3) ∉ V ℤ ∧
      evaluation (mapFixed (Int.castRingHom (ZMod 2)) (split (2 : ℤ) 3)) ∈ V (ZMod 2) := by
  rw [mapFixed_split, evaluation_split_mem_V_iff, evaluation_split_mem_V_iff]
  decide

end SHIGURE.Transport.Constraint.Ledger
