import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolDefect

/-! # Terminal values of the signed second column -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Exhaustion.Equations
open Exhaustion.Equations.Protocol Milnor CountableTower CountableTower.Tower
namespace Prefix
variable (b : ℕ → ℤ)

/-- In stage n+1 the last retained equation gives the preceding entry. -/
theorem penultimate (n : ℕ) :
    solve (n+1) (initialRows b (n+1)) 0 ⟨n,Nat.le_succ n⟩ = b n := by
  have h := congrFun (solve_eq (n+1) (initialRows b (n+1)) 0)
    ⟨n,(visible ℤ n (n+1)).mpr (Nat.lt_succ_self n)⟩
  change _ - 2 * solve (n+1) (initialRows b (n+1)) 0 ⟨n+1,Nat.le_refl _⟩ = b n at h
  rw [solve_last,mul_zero,sub_zero] at h
  exact h

/-- Restricting the next primitive retains that preceding entry. -/
theorem cut_last (n : ℕ) :
    Pair.source (matrix n) ((restriction n).f 0 (primitives b (n+1))) ⟨n,Nat.le_refl n⟩ =
      b n := by
  refine (congrArg (fun v : ULift.{0} ((prefixStage ℤ).vars n → ℤ) =>
    v.down ⟨n,Nat.le_refl n⟩)
    (coordinates_apply (transition (prefixStage ℤ) n) (a := 0) (b := 0) rfl
      (primitives b (n+1)))).trans ?_
  change Pair.source (matrix (n+1)) ((Pair.source (matrix (n+1))).symm
    (solve (n+1) (initialRows b (n+1)) 0)) ⟨n,Nat.le_succ n⟩ = b n
  rw [AddEquiv.apply_symm_apply,penultimate]

/-- The terminal coordinate of minus the shift difference is positive b. -/
theorem defect_last (n : ℕ) :
    Pair.source (matrix n) ((defect b).val n) ⟨n,Nat.le_refl n⟩ = b n := by
  change Pair.source (matrix n)
    (-((show (level n).X 0 from primitives b n) - (restriction n).f 0 (primitives b (n+1)))) ⟨n,Nat.le_refl n⟩ = b n
  rw [neg_sub,map_sub,Pi.sub_apply,cut_last]
  change _ - Pair.source (matrix n) ((Pair.source (matrix n)).symm
    (solve n (initialRows b n) 0)) ⟨n,Nat.le_refl n⟩ = _
  rw [AddEquiv.apply_symm_apply,solve_last,sub_zero]

end Prefix

end SHIGURE.Protocol
