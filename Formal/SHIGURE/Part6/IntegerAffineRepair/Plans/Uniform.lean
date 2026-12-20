import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Minimum
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Negative

/-! # No readings on a uniformly insoluble coset

## Implementation notes

Theorems 21.23 and 21.25. If the joint integer system fails, the
compiler cannot return a pair anchored at a soluble point. The optimal
program then stops immediately and reports impossibility. This remains
true for an empty table and for a lattice with no generators.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith Query Query.Decision Query.Enumeration LocalVisibility.Affine
universe j

/-- An immediate stop executes with zero budget for any replies, including
those outside the image of the observation. -/
private theorem execute_empty {I : Type*} {A : I → Type*} {Z : Type*}
    {r : Rule A Z} {z : Z} (d : r [] = some (.inr z)) (y : ∀ i, A i) :
    execute r y [] 0 = some z := by
  have h : Runs (fun i (_ : Unit) => y i) r () [] [] z := .stop d
  exact h.execute_eq (le_refl 0)

variable {n p q k : ℕ} {J : Type j} [DecidableEq J] (P : Data ℤ n p q k) (O : Rows ℤ J n)

local notation "Q" => (fun j (v : P.F) => O.ask j (Subtype.val v))
local notation "δ" => (fun v : P.F => P.E.Decision (Subtype.val v))
local notation "ν" => (fun v : P.F => P.E.Valid (Subtype.val v))
variable (cols : List J) (all : ∀ j, j ∈ cols)

include all in
/-- Both generated programs stop with the appropriate negative answer
without consulting any entry of the reply function. -/
theorem no_anchor_programs (h : P.anchor integerStrategy = none) :
    (∃ r, P.solveIntegerDecision O cols all = .inr ([], r) ∧
      ∀ y, execute r y [] 0 = some false) ∧
    (∃ r, P.solveIntegerNumerical O cols all = .inr ([], r) ∧
      ∀ y, execute r y [] 0 = some none) := by
  have bad := (P.anchor_none_iff integerStrategy).mp h
  have hn (x : P.F) := P.uniform_failure integerStrategy h x.val x.property
  let x : P.F := ⟨P.v₀, P.origin_mem⟩
  constructor
  · cases g : P.solveIntegerDecision O cols all with
    | inl pair =>
      obtain ⟨_, hv, _, _, sol, _⟩ := P.solveIntegerDecision_negative O cols all g
      exact (bad ⟨_, hv, sol⟩).elim
    | inr proc =>
      obtain ⟨js, r⟩ := proc
      have hm := (P.solveIntegerDecision_optimal O cols all g).2.2
      have z := hm.1.symm.trans (hm.2.trans (adaptiveCount_zero (valid := δ) Q false fun v => (hn v).1))
      have he : js = [] := List.length_eq_zero_iff.mp ((ENat.coe_inj (b := 0)).mp z)
      subst js
      obtain ⟨b, run, _, dec⟩ := P.solveIntegerDecision_runs O cols all g x
      have e : b = false := Bool.eq_false_iff.mpr fun ht =>
        bad ⟨_, x.property, dec.mp ht⟩
      subst b
      exact ⟨r, rfl, execute_empty (runs_nil_iff.mp run)⟩
  · cases g : P.solveIntegerNumerical O cols all with
    | inl pair =>
      obtain ⟨_, hv, _, _, sol, _⟩ := P.solveIntegerNumerical_negative O cols all g
      exact (bad ⟨_, hv, sol⟩).elim
    | inr proc =>
      obtain ⟨js, r⟩ := proc
      have hm := (P.solveIntegerNumerical_optimal O cols all g).2.2
      have z := hm.1.symm.trans (hm.2.trans (adaptiveCount_zero (valid := ν) Q none fun v => (hn v).2))
      have he : js = [] := List.length_eq_zero_iff.mp ((ENat.coe_inj (b := 0)).mp z)
      subst js
      obtain ⟨b, run, _, valid⟩ := P.solveIntegerNumerical_runs O cols all g x
      cases b with
      | none => exact ⟨r, rfl, execute_empty (runs_nil_iff.mp run)⟩
      | some a => exact (bad ⟨_, x.property, a, valid⟩).elim

end SHIGURE.Correction.Effective.Data
