import Formal.SHIGURE.Part6.RepairObservation.Plans.Known
import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Cost

/-! # Generating the optimal list and procedure on a field

## Implementation notes

Proposition 21.9. The same enumeration is used for both scan criteria.
The table of labels need only be complete. It may repeat column names.
The result includes a list without repetitions and the actual history
rule. The static lower bound transfers to every terminating adaptive
competitor by Theorem 21.6.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith Query Query.Decision Query.Enumeration

universe r j
variable {K : Type r} [Field K] [DecidableEq K] {n p q l : ℕ}
  {J : Type j} [LinearOrder J] (D : Mat K q p) (B : Mat K q n) (b : Fin q → K)
  (L : Mat K l n) (s : Fin l → K) (A : Matrix J (Fin n) K)
variable (cols : List J) (all : ∀ j, j ∈ cols)

/-- Procedure for the decision task, or failure if no sufficient list exists. -/
def decisionPlan : Option (List J × Rule (fun _ : J => K) Bool) :=
  generate (fieldDecision D B b L s A) cols

/-- Procedure for a fully evaluated numerical answer, including the failure tag. -/
def numericalPlan :
    Option (List J × Rule (fun _ : J => K) (Option (Fin p → K))) :=
  generate (fieldNumerical D B b L s A) cols

local notation "Q" => ask (inputs L s) (probes A)
local notation "E" => problem D B b

include all in
/-- The generated Boolean procedure reads exactly the selected minimum set
and attains the unrestricted optimum. -/
theorem decisionPlan_some {js r} (h : decisionPlan D B b L s A cols = some (js, r)) :
    js.Nodup ∧ Selects (observe Q (js.toFinset : Set J)) (fun v => (E).Decision v.val) ∧
    (∀ t : Finset J, Selects (observe Q (t : Set J)) (fun v => (E).Decision v.val) →
      js.length ≤ t.card) ∧ Correct Q (fun v => (E).Decision v.val) r ∧
    worstCount Q r = js.length ∧ worstCount Q r =
      adaptiveCount Q (fun v => (E).Decision v.val) := by
  have d := fieldDecision_decodes D B b L s A
  obtain ⟨nd, hs, hm⟩ := d.minimum all h
  exact ⟨nd, hs, hm, d.correct h, d.worst_eq all h,
    (d.optimal all h ((E).decision_staticCount (probes A)
      (Correction.known L.mulVecLin s))).1⟩

include all in
/-- The numerical procedure is optimal among arbitrary decision rules
returning a correction or the failure symbol. -/
theorem numericalPlan_some {js r} (h : numericalPlan D B b L s A cols = some (js, r)) :
    js.Nodup ∧ Selects (observe Q (js.toFinset : Set J)) (fun v => (E).Valid v.val) ∧
    (∀ t : Finset J, Selects (observe Q (t : Set J)) (fun v => (E).Valid v.val) →
      js.length ≤ t.card) ∧ Correct Q (fun v => (E).Valid v.val) r ∧
    worstCount Q r = js.length ∧ worstCount Q r =
      adaptiveCount Q (fun v => (E).Valid v.val) := by
  have d := fieldNumerical_decodes D B b L s A
  obtain ⟨nd, hs, hm⟩ := d.minimum all h
  exact ⟨nd, hs, hm, d.correct h, d.worst_eq all h,
    (d.optimal all h ((E).numerical_staticCount (probes A)
      (Correction.known L.mulVecLin s))).1⟩

/-- Each decision run gives the correct Boolean with the scheduled budget. -/
theorem decisionPlan_runs {js r} (h : decisionPlan D B b L s A cols = some (js, r))
    (v : inputs L s) :
    ∃ z, Runs Q r v [] js z ∧ execute r (fun j => Q j v) [] js.length = some z ∧
      (E).Decision v.val z :=
  (fieldDecision_decodes D B b L s A).runs h v

/-- An actual input recovers a valid numerical answer from its replies. -/
theorem numericalPlan_runs {js r} (h : numericalPlan D B b L s A cols = some (js, r))
    (v : inputs L s) :
    ∃ z, Runs Q r v [] js z ∧ execute r (fun j => Q j v) [] js.length = some z ∧
      (E).Valid v.val z :=
  (fieldNumerical_decodes D B b L s A).runs h v

include all in
/-- A negative result for the decision task refutes every terminating rule. -/
theorem decisionPlan_none :
    decisionPlan D B b L s A cols = none ↔
      ¬ ∃ r, Correct Q (fun v => (E).Decision v.val) r :=
  (fieldDecision_decodes D B b L s A).failure_iff all

include all in
/-- A negative numerical search result refutes every terminating rule. -/
theorem numericalPlan_none :
    numericalPlan D B b L s A cols = none ↔
      ¬ ∃ r, Correct Q (fun v => (E).Valid v.val) r :=
  (fieldNumerical_decodes D B b L s A).failure_iff all

end SHIGURE.Correction.Effective
