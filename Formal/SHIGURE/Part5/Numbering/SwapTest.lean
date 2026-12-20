import Formal.SHIGURE.Part5.Numbering.SwapAction
import Mathlib.Data.ZMod.Basic

/-!
# 例D.10　同じ二根における係数の比較

## Implementation notes

二根の関数に同じ交換を施したとき、対角上の単位が反対称になるかどうかは
係数に依存する。一点だけの指示関数はどちらでも不変にならない。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Swap

variable (Λ : Type*) [Ring Λ]

/-- 例D.10 の対角部分の正負例。 -/
theorem fixed_test [Nontrivial Λ] :
    (fun _ : Bool => (1 : Λ)) ∈ fixed (exchange Λ) ∧
      (fun b : Bool => if b then (1 : Λ) else 0) ∉ fixed (exchange Λ) := by
  rw [fixed_iff, fixed_iff]
  simp

/-- 例D.10 の二元体の対角は反対称でもある。 -/
theorem anti_two : (fun _ : Bool => (1 : ZMod 2)) ∈ anti (exchange (ZMod 2)) := by
  rw [mem_anti]
  funext i
  change (1 : ZMod 2) = -1
  decide

/-- 例D.10 の有理数係数では対角上の単位は反対称にならない。 -/
theorem not_anti_rat : (fun _ : Bool => (1 : ℚ)) ∉ anti (exchange ℚ) := by
  intro h
  have q := congrFun ((mem_anti _ _).mp h) false
  change (1 : ℚ) = -1 at q
  exact (by decide : (1 : ℚ) ≠ -1) q

end SHIGURE.Diagnostic.Swap
