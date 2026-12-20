import Formal.SHIGURE.Part6.RepairObservation.Restore.Failure
import Formal.SHIGURE.Part6.RepairObservation.Linear.InputChange
import Formal.SHIGURE.Part6.RepairObservation.Linear.Recode

/-! # Numerical programs on represented inputs

## Implementation notes

Proposition 21.9. A decision returns a Boolean, whereas a numerical
result also needs the inverse correction chart. Convert each terminal
instruction by that chart, leaving every request and failure tag intact.
A surjection onto the known fiber allows distinct records of the same
parameter. It is needed only to transfer the optimum or lift a pair,
not to execute the program at a given record.
-/

namespace SHIGURE.Correction
open Query.Decision

variable {k X H Y I J : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  [AddCommGroup I] [Module k I] {n d t l : ℕ}
  (E : Correction k X H Y) (a : X ≃ₗ[k] (Fin n → k))
  (b : H ≃ₗ[k] (Fin d → k)) (c : Y ≃ₗ[k] (Fin t → k))
  (i : I ≃ₗ[k] (Fin l → k)) (L : X →ₗ[k] I) (s : I) (query : J → X →ₗ[k] k)
  [DecidableEq k] [DecidableEq J] (cols : List J) (all : ∀ j, j ∈ cols)
  {W : Type*} (input : W → {v // L v = s}) (read : J → W → k)
  (reply : ∀ j w, read j w = query j (input w).val)

local notation "Q" => (fun j (x : {v // L v = s}) => query j (Subtype.val x))

local notation "valid" => (fun x : {v // L v = s} => E.Valid (Subtype.val x))
local notation "decode" => (Option.map b.symm)

include reply

/-- The generated numerical program recovers a full original vector
or the failure symbol within budget, using only the actual replies. -/
theorem represented_numerical_runs {js rule}
    (plan : E.solveInCoordinates a b c i L s query cols all = .inr (js, rule)) (w : W) :
    ∃ z, Runs read (recode decode rule) w [] js z ∧
      execute (recode decode rule) (fun j => read j w) [] js.length = some z ∧
      E.Valid (input w).val z := by
  obtain ⟨z, h, _, ok⟩ := E.solveInCoordinates_runs a b c i L s query cols all plan (input w)
  have run := ((runs_on_input_iff (q := Q) (p := read) input reply rule w [] js z).mpr h)
    |>.recode_output decode
  exact ⟨_, run, run.execute_eq le_rfl, (E.valid_inCoordinates_iff a b c _ z).mp ok⟩

variable (cover : Function.Surjective input)
include cover

/-- Even among all adaptive rules returning original vectors on a
covering family of records, the decoded program attains the minimum. -/
theorem represented_numerical_optimal {js rule}
    (plan : E.solveInCoordinates a b c i L s query cols all = .inr (js, rule)) :
    Correct read (fun w => E.Valid (input w).val) (recode decode rule) ∧
      worstCount read (recode decode rule) = js.length ∧
      worstCount read (recode decode rule) =
        adaptiveCount read (fun w => E.Valid (input w).val) := by
  obtain ⟨ok, budget, opt⟩ := E.solveInCoordinates_optimal a b c i L s query cols all plan
  have hc : Correct Q valid (recode decode rule) :=
    ok.recode_output decode fun v z => (E.valid_inCoordinates_iff a b c v.val z).mp
  have cost : worstCount read (recode decode rule) = worstCount Q rule :=
    (worstCount_recode read _ _).trans (worst_on_input (p := read) (q := Q)
      input reply cover rule (fun qs => (qs.length : ℕ∞)))
  have best : adaptiveCount read (fun w => E.Valid (input w).val) = adaptiveCount Q valid :=
    adaptive_on_input (p := read) (q := Q) input reply cover valid (fun qs => (qs.length : ℕ∞))
  exact ⟨(correct_on_input_iff (q := Q) (p := read) input reply cover valid _).mpr hc,
    cost.trans budget, cost.trans (opt.trans best.symm)⟩

/-- A rejected numerical plan excludes all adaptive competitors on
the represented inputs. Both records can individually have solutions. -/
theorem represented_numerical_failure {v u}
    (plan : E.solveInCoordinates a b c i L s query cols all = .inl (v, u)) :
    (∃ w w' : W, (input w).val = a.symm v ∧ (input w').val = a.symm (v + u) ∧
      (∀ j, read j w' = read j w) ∧ E.Solvable (input w).val ∧
      ¬ ∃ z, E.Valid (input w).val z ∧ E.Valid (input w').val z) ∧
      ¬ ∃ r, Correct read (fun w => E.Valid (input w).val) r := by
  obtain ⟨hx, _, hy, agree, yes, _, pair, bad⟩ :=
    E.solveInCoordinates_failure a b c i L s query cols all plan
  obtain ⟨w, hw⟩ := cover ⟨_, hx⟩
  obtain ⟨w', hw'⟩ := cover ⟨_, hy⟩
  refine ⟨⟨w, w', ?_⟩, ?_⟩
  · rw [hw, hw', map_add]
    refine ⟨rfl, rfl, fun j => ?_, yes, pair⟩
    rw [reply, reply, hw, hw']
    exact agree j
  · rintro ⟨r, hr⟩
    exact bad ⟨r, (correct_on_input_iff (q := Q) (p := read) input reply cover valid r).mp hr⟩

end SHIGURE.Correction
