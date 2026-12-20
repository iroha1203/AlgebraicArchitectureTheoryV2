import Formal.SHIGURE.Part6.RepairObservation.Plans.Branches
import Formal.SHIGURE.Part6.RepairObservation.Plans.Minimum

/-! # The two preliminary failure branches

## Implementation notes

Proposition 21.9 distinguishes the empty input set from the case
where inputs exist but no correction does. The generated programs
in both cases stop on the empty history. This follows from the very
first candidate in the ordered enumeration, including on an empty
menu, without any need to evaluate a row.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith Query Query.Decision Query.Enumeration

/-- The actual search starts from the empty list. -/
theorem orders_empty_first {J : Type*} [DecidableEq J] (cols : List J) :
    ∃ tail, orders cols = [] :: tail := by
  have mem : [] ∈ orders cols := mem_orders_iff.mpr (List.nil_sublist _)
  have ord := ordered cols
  cases e : orders cols with
  | nil => rw [e] at mem; cases mem
  | cons js rest =>
    rw [e] at mem ord
    rcases List.mem_cons.mp mem with eq | h
    · exact ⟨rest, by rw [eq]⟩
    · have le := (List.pairwise_cons.mp ord).1 [] h
      have hn : js = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
      exact ⟨rest, by rw [hn]⟩

/-- An always-available constant answer compiles to a zero-question rule. -/
theorem generate_constant {J Z : Type*} [DecidableEq J] (A : J → Type*)
    (cols : List J) (z : Z) :
    generate (constant A z) cols = some ([], plan [] (fun _ => some z)) := by
  obtain ⟨tail, eq⟩ := orders_empty_first cols
  rw [generate, schedule, eq]
  rfl

universe r j
variable {K : Type r} [Field K] [DecidableEq K] {n p q l : ℕ}
  {J : Type j} [LinearOrder J] (D : Mat K q p) (B : Mat K q n) (b : Fin q → K)
  (L : Mat K l n) (s : Fin l → K) (A : Matrix J (Fin n) K)
variable (cols : List J)

/-- The common interface to the two zero-query branches. -/
theorem constant_plans
    (h : fieldDecision D B b L s A = constant _ false ∧
      fieldNumerical D B b L s A = constant _ none) :
    decisionPlan D B b L s A cols = some ([], plan [] (fun _ => some false)) ∧
    numericalPlan D B b L s A cols = some ([], plan [] (fun _ => some none)) := by
  change generate (fieldDecision D B b L s A) cols = _ ∧
    generate (fieldNumerical D B b L s A) cols = _
  rw [h.1, h.2]
  exact ⟨generate_constant _ _ _, generate_constant _ _ _⟩

/-- When the given known-information equations have no solution,
neither program ever queries any input. -/
theorem empty_plans (h : ¬ ∃ v, L *ᵥ v = s) :
    decisionPlan D B b L s A cols = some ([], plan [] (fun _ => some false)) ∧
    numericalPlan D B b L s A cols = some ([], plan [] (fun _ => some none)) := by
  exact constant_plans D B b L s A cols
    (field_empty _ _ _ _ _ A ((known_none_iff D B b L s).mpr h))

/-- When the first solver returns an origin and the joint solver fails,
the programs stop after zero requests even though there are actual inputs. -/
theorem insoluble_plans {P} (h : known D B b L s = some P)
    (ha : P.anchor (fieldStrategy K) = none) :
    (∃ v, L *ᵥ v = s) ∧
    decisionPlan D B b L s A cols = some ([], plan [] (fun _ => some false)) ∧
    numericalPlan D B b L s A cols = some ([], plan [] (fun _ => some none)) := by
  refine ⟨⟨_, (known_coordinates _ _ _ _ _ h).1⟩, ?_⟩
  exact constant_plans D B b L s A cols (field_insoluble D B b L s A h ha)

end SHIGURE.Correction.Effective
