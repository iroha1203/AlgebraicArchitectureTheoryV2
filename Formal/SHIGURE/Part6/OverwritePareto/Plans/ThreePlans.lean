import Formal.SHIGURE.Part6.OverwritePareto.Plans.ThreePrices

/-! # A physical Pareto plan missed by every positive scalarization

## Implementation notes

Compile the same primitive network for all three prescribed edge
sets. The complete search recovers a correct rule at the middle
price. The simultaneous scalar search always selects a different
price, even when the two extreme prices tie.
-/

namespace SHIGURE.Ariadne.Overwrite.TwoReadings

open Quiver Network Primitives SHIGURE.Overwrite.Pareto
open scoped SHIGURE.Ariadne.Overwrite
open Correction.Effective Query Query.Decision Query.DecisionTree Matrix
open scoped NNRat

variable (R : Type*) [Field R]

local notation "Q" => Correction.ask (domain (plane R)) (probes (1 : Smith.Mat R 2 2))
local notation "P" => (fun (s : Option (Fin 2)) (v : domain (plane R)) =>
  Primitives.Writes (network R) (target s) (Subtype.val v))

/-- Both permitted queries are enumerated. -/
theorem all_questions : ∀ j : Fin 2, j ∈ [0, 1] := by decide

/-- Exhaustion of the three prescribed sets. -/
theorem all_scopes : ∀ s : Option (Fin 2), s ∈ [some 0, some 1, none] := by decide

variable [DecidableEq R]

/-- The field algorithm from the edge data and the two query rows. -/
def run :=
  (network R).fieldWrites target FiniteParallel.key FiniteParallel.rows (plane R)
    (1 : Smith.Mat R 2 2) [0, 1] all_questions (fun _ => inferInstance)

/-- For each supplied schedule, rejection is exact and any returned
decoder gives valid replacement values or a valid failure reply. -/
theorem run_spec : Solves Q P (run R) :=
  (network R).fieldWrites_spec target FiniteParallel.key FiniteParallel.rows (plane R)
    (1 : Smith.Mat R 2 2) [0, 1] all_questions (fun _ => inferInstance)

/-- The final example of §21.14 realized by two actual translations.
The complete search includes a rule costing (2,2) for every choice
of positive weights. The weighted minimizer never has this price. -/
theorem result (α β : ℚ≥0) (ha : 0 < α) (hb : 0 < β) :
    ∃ ps p, solve (run R) fee askCost [some 0, some 1, none] [0, 1] α β = .inr (ps, p) ∧
      (∀ x, x ∈ prices fee askCost ps ↔ x ∈ Nonconvex.prices) ∧
      (∀ d ∈ ps, Correct Q (P d.scope) d.rule) ∧
      (∃ d ∈ ps, d.price fee askCost = (2, 2)) ∧ p ∈ ps ∧ p.price fee askCost ≠ (2, 2) := by
  cases e : solve (run R) fee askCost [some 0, some 1, none] [0, 1] α β with
  | inl tests =>
    have no := ((run_spec R).solve_failure_iff all_scopes all_questions).mp ⟨tests, e⟩
    exact (no ⟨none, ∅, sufficient_both R ∅⟩).elim
  | inr pair =>
    obtain ⟨ps, p⟩ := pair
    obtain ⟨hf, hc, hp, hm⟩ := (run_spec R).solve_positive all_scopes all_questions ha hb e
    have list (x : Price) := (hf x).trans (minimal_iff R x)
    have middle := Nonconvex.middle_not_least ha hb
    refine ⟨ps, p, rfl, list, fun d hd => (hc d hd).2,
      mem_prices.mp ((list _).mpr middle.1.1), hp, ?_⟩
    intro he
    rw [he] at hm
    exact middle.2 (fun y hy => hm y ((minimal_iff R y).mpr hy).1)

end SHIGURE.Ariadne.Overwrite.TwoReadings
