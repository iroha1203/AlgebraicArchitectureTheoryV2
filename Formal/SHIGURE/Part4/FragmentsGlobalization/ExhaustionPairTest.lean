import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionSchedule
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionEquationTower

/-! # The two-variable rows of (13.4) as a test of Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open Ariadne.Piece
namespace Equations.Protocol
variable (R : Type u) [CommRing R]

/-- The two adjacent coordinates on which an equation depends. -/
def pair (n : ℕ) : Set ℕ := {n,n+1}

/-- The linear part of the protocol equations in (13.4). -/
def rows : Rows (fun _ : ℕ => R) (fun _ : ℕ => R) where
  reads := pair
  finite n := (Set.finite_singleton _).insert _
  run n :=
    { toFun := fun x => x ⟨n,Or.inl rfl⟩ - 2 * x ⟨n+1,Or.inr rfl⟩
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply,mul_add]
        exact (sub_add_sub_comm _ _ _ _).symm }

/-- Stage n retains exactly the variables through n. -/
def prefixStage : Schedule (rows R) :=
  earliest (rows R) (U := fun n => Set.Iic n)
    (fun _ _ h _ p => le_trans p h) (fun i => ⟨i,Nat.le_refl i⟩)

/-- All equations strictly before n are included and the next is excluded. -/
theorem visible (i n : ℕ) : i ∈ (prefixStage R).eqs n ↔ i < n := by
  change ({i,i+1} : Set ℕ) ⊆ Set.Iic n ↔ _
  rw [Set.insert_subset_iff,Set.singleton_subset_iff,Set.mem_Iic,Set.mem_Iic]
  exact ⟨And.right,fun h => ⟨h.le,h⟩⟩

/-- This is the actual differential read on the original variables. -/
theorem equation (x : ℕ → R) (i : ℕ) :
    global (rows R) x i = x i - 2 * x (i+1) := rfl

end Equations.Protocol

end SHIGURE.Exhaustion
