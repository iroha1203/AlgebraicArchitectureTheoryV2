import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Weighted

/-! # Charging one physical reading in Examples 21.29 and 21.33

## Implementation notes

A common answer is an empty schedule. If two inputs share no answer,
every correct history rule must ask a first question, even if later
questions depend on the replies. For the singleton menu this forces its
entire price. The explicit one-step decoder uses only the recorded value.
The proofs keep static selection separate from adaptive correctness.
-/

namespace SHIGURE.Query.Decision
open scoped NNReal ENNReal
variable {U Y Z : Type*} {valid : U → Z → Prop}

/-- API for the zero rows of the examples. The same answer works for
the empty static set and the rule which immediately stops. -/
theorem costs_zero_of_common {J : Type*} {A : J → Type*} (q : ∀ j, U → A j)
    (c : J → ℝ≥0) (z : Z) (ok : ∀ x, valid x z) :
    staticCost q valid c = 0 ∧ adaptiveCost q valid c = 0 := by
  refine ⟨bot_unique ?_, adaptiveCost_zero q c z ok⟩
  have h : Selects (observe q (∅ : Finset J)) valid := ⟨fun _ => z, ok⟩
  have b : staticCost q valid c ≤ setCost c ∅ :=
    minCost_le (P := fun s : Finset J => Selects (observe q s) valid) c (s := ∅) h
  rw [setCost_eq_coe, Finset.sum_empty, ENNReal.coe_zero] at b
  exact b

/-- Ask the only available question once, then decode its actual reply. -/
def readAndDecode (reply : Y → Z) : Rule (fun _ : Unit => Y) Z :=
  plan [()] fun h => h.head?.map fun y => reply y.2

variable (q : Unit → U → Y) (c : Unit → ℝ≥0)

/-- The one-step procedure has a terminating execution on every input. -/
theorem runs_readAndDecode (reply : Y → Z) (x : U) :
    Runs q (readAndDecode reply) x [] [()] (reply (q () x)) :=
  .ask rfl (.stop rfl)

/-- A decoder accepting every realized answer gives a correct procedure. -/
theorem correct_readAndDecode (reply : Y → Z) (ok : ∀ x, valid x (reply (q () x))) :
    Correct q valid (readAndDecode reply) :=
  fun x => ⟨[()], _, runs_readAndDecode q reply x, ok x⟩

/-- A single input with no answer in common with another one forces
a nonempty execution of any correct rule, counting all repetitions. -/
theorem price_le_worstCost_of_incompatible (x y : U)
    (bad : ∀ z, valid x z → ¬ valid y z) {r : Rule (fun _ : Unit => Y) Z}
    (hc : Correct q valid r) : (c () : ℝ≥0∞) ≤ worstCost q r c := by
  obtain ⟨js, z, e, hz⟩ := hc x
  cases js with
  | nil =>
    exact (bad z hz (hc.valid_of_runs (.stop (runs_nil_iff.mp e)))).elim
  | cons j js =>
    cases j
    refine le_trans ?_ (e.runCost_le_worstCost c)
    rw [runCost_cons]
    exact le_self_add

/-- Examples 21.29 and 21.33. The one reading is necessary and
sufficient in both optimizations whenever a pair forces a question
and the answer can be decoded from that reading. -/
theorem costs_of_single_reading (reply : Y → Z)
    (ok : ∀ x, valid x (reply (q () x))) (x y : U)
    (bad : ∀ z, valid x z → ¬ valid y z) :
    staticCost q valid c = c () ∧ adaptiveCost q valid c = c () := by
  have h : Selects (observe q ({()} : Finset Unit)) valid :=
    ⟨fun b => reply (b.val ⟨(), Finset.mem_singleton_self ()⟩), ok⟩
  have ub : staticCost q valid c ≤ setCost c {()} :=
    minCost_le (P := fun s : Finset Unit => Selects (observe q s) valid) c (s := {()}) h
  rw [setCost_eq_coe, Finset.sum_singleton] at ub
  have lb : (c () : ℝ≥0∞) ≤ adaptiveCost q valid c :=
    le_adaptiveCost fun _ hc => price_le_worstCost_of_incompatible q c x y bad hc
  have mid := adaptiveCost_le_staticCost q valid c
  exact ⟨le_antisymm ub (lb.trans mid), le_antisymm (mid.trans ub) lb⟩

end SHIGURE.Query.Decision
