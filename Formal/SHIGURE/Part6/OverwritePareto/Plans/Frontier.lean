import Formal.SHIGURE.Part6.OverwritePareto.Plans.Prices

/-! # The physical frontier for Example 21.29

## Implementation notes

The prices in this test are read from the constructed plans. We first
exclude the dominated feasible price and show that neither remaining
pair dominates the other. This yields a test of the entire algorithm
with the input matrices, the designated edge sets and the field
operations as its only data.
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

/-- The two tradeoffs survive and the third price is strictly dominated. -/
theorem minimal_iff (x : Price) :
    Minimal (· ∈ attainable Q P charge (fun _ => 1)) x ↔
      x = (0, 1) ∨ x = (1, 0) := by
  constructor
  · rintro ⟨h, hmin⟩
    rcases (attainable_iff R x).mp h with h | h | rfl
    · exact Or.inl h
    · exact Or.inr h
    · have h' := hmin ((attainable_iff R (0, 1)).mpr (Or.inl rfl))
        ⟨zero_le_one, le_rfl⟩
      exact (not_le_of_gt zero_lt_one h'.1).elim
  · rintro (rfl | rfl)
    · refine ⟨(attainable_iff R _).mpr (Or.inl rfl), ?_⟩
      intro y hy he
      rcases (attainable_iff R _).mp hy with rfl | rfl | rfl
      · exact le_rfl
      · exact (not_le_of_gt zero_lt_one he.1).elim
      · exact (not_le_of_gt zero_lt_one he.1).elim
    · refine ⟨(attainable_iff R _).mpr (Or.inr (Or.inl rfl)), ?_⟩
      intro y hy he
      rcases (attainable_iff R _).mp hy with rfl | rfl | rfl
      · exact (not_le_of_gt zero_lt_one he.2).elim
      · exact le_rfl
      · exact (not_le_of_gt zero_lt_one he.2).elim

/-- The two distinct prices are returned with actual decoders for the
original physical assignments, for every pair of positive scalar weights. -/
theorem result (α β : ℚ≥0) (ha : 0 < α) (hb : 0 < β) :
    ∃ ps p, solve (runField R) charge (fun _ => 1) [false, true] [0] α β = .inr (ps, p) ∧
      (∀ x, x ∈ prices charge (fun _ => 1) ps ↔ x = (0, 1) ∨ x = (1, 0)) ∧
      (∀ a ∈ ps, Correct Q (P a.scope) a.rule) ∧ p ∈ ps := by
  have all : ∀ s : Bool, s ∈ [false, true] := by decide
  cases e : solve (runField R) charge (fun _ => 1) [false, true] [0] α β with
  | inl tests =>
    have no := ((runField_spec R).solve_failure_iff all covers).mp ⟨tests, e⟩
    exact (no ⟨true, ∅, (sufficient R _ _).mpr (Or.inl rfl)⟩).elim
  | inr pair =>
    obtain ⟨ps, p⟩ := pair
    obtain ⟨hf, hc, hp, _⟩ := (runField_spec R).solve_positive all covers ha hb e
    exact ⟨ps, p, rfl, fun x => (hf x).trans (minimal_iff R x), fun a h => (hc a h).2, hp⟩

end SHIGURE.Ariadne.Overwrite.FiniteParallel
