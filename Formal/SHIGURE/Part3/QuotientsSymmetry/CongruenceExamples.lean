import Formal.SHIGURE.Part3.QuotientsSymmetry.FiniteTables
import Mathlib.Tactic.FinCases

/-! # Three-state quotient and finite-table examples

Example 9.3 distinguishes current observation equality from stability under
all future operations. Empty requirements give a positive repair instance on
the same nontrivial system; the requested pair gives a negative instance.
-/

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory

namespace ThreeStateExample

/-- Example 9.3's operation and observations as a concrete finite system. -/
abbrev system : UnarySystem Unit (Fin 2) where
  State := Fin 3
  operation _ x := if x = 0 then 0 else 2
  observe x := if x = 2 then 1 else 0

/-- Example 9.3 asks to merge zero and one because their current observations agree before the
operation is applied. -/
def requirement (x y : system.State) : Prop := x = 0 ∧ y = 1

/-- Current observation equality is not stable under the operation. -/
theorem current_kernel_not_stable :
    ¬ ∀ (e : Unit) (x y : system.State), system.observe x = system.observe y →
      system.observe (system.operation e x) = system.observe (system.operation e y) := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (h () 0 1 (by decide))

/-- The empty word and the single operation suffice to compute the upper bound of (9.3) in Example
9.3. -/
theorem observation_eq_bot : observationCongruence system = ⊥ := by
  apply OperationCongruence.ext_rel
  intro x y
  rw [OperationCongruence.bot_iff]
  constructor
  · intro h
    have hzero := h []
    have hone := h [()]
    fin_cases x <;> fin_cases y <;> simp_all [system, UnarySystem.word]
  · rintro rfl
    exact (observationCongruence system).toSetoid.refl' x

/-- In Example 9.3 stability adds the pair (0, 2) to (0, 1), forcing the lower bound of (9.3) to be
universal. -/
theorem generated_eq_top : generated system requirement = ⊤ := by
  have h01 : generated system requirement 0 1 :=
    requirement_le_generated system requirement 0 1 ⟨rfl, rfl⟩
  have h02 : generated system requirement 0 2 :=
    (generated system requirement).stable () h01
  have from_zero (x : Fin 3) : generated system requirement 0 x := by
    fin_cases x
    · exact (generated system requirement).toSetoid.refl' 0
    · exact h01
    · exact h02
  apply le_antisymm le_top
  intro x y _
  exact (generated system requirement).toSetoid.trans'
    ((generated system requirement).toSetoid.symm' (from_zero x)) (from_zero y)

end ThreeStateExample

namespace ThreeStateExample

/-- Theorem 9.5 rules out the repair in Example 9.3 because the generated relation is universal and
behavior separates zero from one. -/
theorem no_quotient_repair : ¬ Nonempty (QuotientRepair system requirement) := by
  intro h
  have hle := (quotientRepair_nonempty_iff system requirement).mp h
  rw [generated_eq_top, observation_eq_bot] at hle
  have heq : (0 : system.State) = 1 :=
    (OperationCongruence.bot_iff (A := system) 0 1).mp
      (hle ((OperationCongruence.top_iff (A := system) 0 1).mpr trivial))
  exact (by decide : (0 : system.State) ≠ 1) heq

/-- The identity quotient realizes empty requirements on this same system. -/
theorem empty_requirement_repair :
    Nonempty (QuotientRepair system (fun _ _ => False)) :=
  ⟨QuotientRepair.identity system⟩

/-- The actual finite pair table for Example 9.3's identification request. -/
def requirementTable : PairTable system := {(0, 1)}

/-- The named pair table presents exactly the mathematical requirement. -/
theorem requirementTable_mem (x y : system.State) :
    (x, y) ∈ requirementTable ↔ requirement x y := by
  simp only [requirementTable, Finset.mem_singleton, Prod.mk.injEq, requirement]

/-- The finite decision procedure accepts the empty table on the three-state system. -/
theorem finite_empty_requirement_test : finiteRepairTest system ∅ = true := by
  apply (finiteRepairTest_correct system ∅).mpr
  simpa only [Finset.notMem_empty] using empty_requirement_repair

/-- The finite decision procedure rejects Example 9.3's explicit pair table. -/
theorem finite_requirement_test : finiteRepairTest system requirementTable = false := by
  cases h : finiteRepairTest system requirementTable with
  | false => rfl
  | true =>
    have hrepair := (finiteRepairTest_correct system requirementTable).mp h
    have hrelation : (fun x y => (x, y) ∈ requirementTable) = requirement :=
      funext fun x => funext fun y => propext (requirementTable_mem x y)
    rw [hrelation] at hrepair
    exact (no_quotient_repair hrepair).elim

end ThreeStateExample

end SHIGURE.QuotientsSymmetry
