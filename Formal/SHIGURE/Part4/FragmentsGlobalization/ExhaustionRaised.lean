import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionGlue
import Formal.SHIGURE.Part4.Ariadne.LocalKernelRestriction

/-! # Transporting degreewise recovery into the universe of the relative complex -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open Ariadne.Piece CountableTower
variable {I : Type u} (A : I → Type v) [∀ i, AddCommGroup (A i)]
  (P : Set I) {U : ℕ → Set I} (m : Monotone U)

/-- Pointwise inverse limit property, retaining only underlying
elements here. The maps on cochains will supply additivity. -/
def Recovers (G : Type u) (M : ℕ → Type v) (r : ∀ n, M (n+1) → M n)
    (p : ∀ n, G → M n) : Prop :=
  ∀ x : ∀ n, M n, (∀ n, x n = r n (x (n+1))) → ∃! y, ∀ n, p n y = x n

/-- Relative restriction remains onto in the common universe. -/
theorem raised_onto (n : ℕ) :
    Function.Surjective (Ariadne.Four.raised.{w}
      (restrict A P (m (Nat.le_succ n)))) := by
  intro x
  obtain ⟨y,e⟩ := step_onto A P m n x.down
  exact ⟨⟨y⟩,congrArg ULift.up e⟩

/-- The unique realization is unchanged by the lifts in Chapter 11. -/
theorem raised (cov : ∀ i, ∃ n, i ∈ U n) :
    Recovers (ULift.{w} ↥(Global A P)) (fun n => ULift.{w} ↥(Relative A P (U n)))
      (fun n => Ariadne.Four.raised (restrict A P (m (Nat.le_succ n))))
      (fun n => Ariadne.Four.raised (project A P (U n))) := by
  intro x hx
  let a : Sections A P m := ⟨fun n => (x n).down,
    (mem_limit_iff (M := fun n => ↥(Relative A P (U n))) (step A P m) _).mpr
      fun n => congrArg ULift.down (hx n)⟩
  obtain ⟨y,e,u⟩ := glue A P m cov a
  exact ⟨⟨y⟩,fun n => congrArg ULift.up (e n),
    fun z hz => congrArg ULift.up (u z.down (fun n => congrArg ULift.down (hz n)))⟩

end SHIGURE.Exhaustion
