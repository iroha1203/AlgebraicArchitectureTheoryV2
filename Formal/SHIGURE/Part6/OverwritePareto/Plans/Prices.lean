import Formal.SHIGURE.Part6.OverwritePareto.Plans.FieldTest
import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Algorithm

/-! # The attainable prices for two prescribed edge sets

## Implementation notes

The additional scope cost of writing the second edge is one.
Each question costs one. At a single written edge the only
question is indispensable, whereas with both edges written
even a free choice to ignore the observation is sufficient.
The proof uses the generated test on the actual table.
-/

namespace SHIGURE.Ariadne.Overwrite.FiniteParallel

open Quiver Network Primitives SHIGURE.Overwrite.Pareto
open scoped SHIGURE.Ariadne.Overwrite
open Correction.Effective Query Query.Decision Query.DecisionTree Matrix
open scoped NNRat

variable (R : Type*) [Field R] [DecidableEq R]

local notation "Q" => Correction.ask (domain (line R)) (probes (1 : Smith.Mat R 1 1))
local notation "P" => (fun (s : Bool) (v : domain (line R)) =>
  Primitives.Writes (data R) (designated s) (Subtype.val v))

/-- The second designation requires one additional edge. -/
def charge (s : Bool) : ℚ≥0 := if s then 1 else 0

/-- The field procedure applies to the whole two-scope problem. -/
theorem runField_spec : Solves Q P (runField R) :=
  (data R).fieldWrites_spec designated key rows (line R)
    (1 : Smith.Mat R 1 1) [0] covers (fun _ => inferInstance)

/-- The permitted reading is necessary only at the smaller designation. -/
theorem sufficient (s : Bool) (t : Finset (Fin 1)) :
    Selects (observe Q t) (P s) ↔ s = true ∨ 0 ∈ t := by
  cases s with
  | false =>
    have h := ((runField_spec R).some_iff false t.toList).symm.trans (field_first R _)
    simp only [Finset.mem_toList, Bool.false_eq_true, false_or] at h ⊢
    refine Iff.trans ?_ h
    apply iff_of_eq
    congr 3 <;> ext i <;> simp
  | true => exact iff_of_true (common_zero R _) (Or.inl rfl)

/-- A finite table with two prices on the frontier and one dominated
price. The zero price pair cannot be attained. -/
theorem attainable_iff (x : Price) :
    x ∈ attainable Q P charge (fun _ => 1) ↔
      x = (0, 1) ∨ x = (1, 0) ∨ x = (1, 1) := by
  have sets (t : Finset (Fin 1)) : t = ∅ ∨ t = {0} := by
    by_cases h : 0 ∈ t
    · exact Or.inr (Finset.ext fun i => by
        rw [Subsingleton.elim i 0]
        exact iff_of_true h (Finset.mem_singleton_self _))
    · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun i => by
        rwa [Subsingleton.elim i 0])
  constructor
  · rintro ⟨s, t, ht, rfl⟩
    rw [sufficient] at ht
    rcases sets t with rfl | rfl <;> cases s <;>
      simp [charge, rationalCost] at ht ⊢
  · rintro (rfl | rfl | rfl)
    · exact ⟨false, {0}, (sufficient R _ _).mpr (Or.inr (Finset.mem_singleton_self _)),
        by simp [charge, rationalCost]⟩
    · exact ⟨true, ∅, (sufficient R _ _).mpr (Or.inl rfl), by simp [charge, rationalCost]⟩
    · exact ⟨true, {0}, (sufficient R _ _).mpr (Or.inl rfl), by simp [charge, rationalCost]⟩

end SHIGURE.Ariadne.Overwrite.FiniteParallel
