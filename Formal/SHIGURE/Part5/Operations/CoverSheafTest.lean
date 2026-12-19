import Formal.SHIGURE.Part5.Operations.CoverSheaf
import Formal.SHIGURE.Part5.Operations.ReadTest

/-!
# 構成16.12　三角形の大域状態の検査

## Implementation notes

同じ被覆と係数で遷移を変える。零状態を直接与え、周期 1 の場合は切断の値から実際の補正が復元できてしまうことを使う。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Operation
namespace Circuit
open Triangle

/-- 例16.14 の三角形で零遷移なら大域切断がある。 -/
theorem zero_global : Nonempty (States cells (fun _ => (0 : Moves noneRelated)) ⊤) := by
  refine ⟨⟨fun _ => 0, ?_⟩⟩
  exact (stateLaw_iff _ _ _).mpr fun _ _ => ⟨fun _ => (zero_add _).symm,fun _ => rfl⟩

/-- 例16.14 の第一の遷移では大域切断がない。 -/
theorem no_pulse_global : ¬ Nonempty (States cells pulse ⊤) := by
  rintro ⟨p⟩
  let n := fun v => stateAt cells pulse p ⟨Sum.inl v,trivial⟩
  apply obstruction_pulse
  rw [obstruction_eq_edgeClass]
  apply (edgeClass_zero_iff _ _ _).mpr
  refine ⟨n, (diff_eq_mismatch_iff _ _ _ _ triangle_simple _).mpr ?_⟩
  rw [zero_add]
  intro e
  rw [transition_forward cells noneRelated pulse triangle_simple]
  have h := stateAt_law cells pulse p e trivial
  exact (h.1 trivial).symm.trans (h.2 trivial)

end Circuit

end SHIGURE.Diagnostic.Operation
