import Formal.SHIGURE.Part6.OccurrenceIdentity.ClosureRules
import Formal.SHIGURE.Part6.OccurrenceIdentity.ConflictSearch
import Formal.SHIGURE.Part6.OccurrenceIdentity.QuotientRecords

/-! # Computing the least functional family and a derivation of failure

Proposition 17.3 connects the finite inference procedure to the intersection
on arbitrary carriers in Theorem 17.2. The result retains the trace even on
success, allowing later queries about any identification.
-/

namespace SHIGURE.Occurrence.Enumeration

universe u
variable {σ : Signature.{u}} {E : σ.SortType → Type u} {P : System (σ := σ) E}
  (I : Enumeration P) [DecidableEq σ.SortType] [∀ s, DecidableEq (E s)]

/-- All proved pairs in derivation order. -/
def pairs : List (Pair (σ := σ) E) := (Rule.trace I.rules).map Rule.conclusion

/-- The computed family, with equivalence obtained from saturation. -/
def computed (s : σ.SortType) : Setoid (E s) where
  r x y := ⟨s, x, y⟩ ∈ I.pairs
  iseqv := I.equivalence_of_closed (· ∈ I.pairs)
    (fun _ hr => Rule.trace_closed I.rules hr) s

/-- Proposition 17.3, finite derivability coincides with membership in the intersection. -/
theorem mem_pairs_iff (s) (x y : E s) :
    ⟨s, x, y⟩ ∈ I.pairs ↔ (P.closure s).r x y := by
  constructor
  · exact Rule.trace_least I.rules (P := fun a => (P.closure a.1).r a.2.1 a.2.2)
      ((I.rules_iff P.closure).mpr ⟨P.closure_extends, P.closure_functional⟩)
  · have h := (I.rules_iff I.computed).mp (fun _ hr => Rule.trace_closed I.rules hr)
    exact P.closure_le I.computed h.1 h.2 s

/-- Effective membership test in the least family, for subsequent quotient computations. -/
def decideClosure (s) (x y : E s) : Decidable ((P.closure s).r x y) :=
  decidable_of_iff _ (I.mem_pairs_iff s x y)

/-- Run saturation once and retain the trace together with a possible conflict. -/
def diagnose : List (Inference (σ := σ) E) × Option (Conflict (σ := σ) E) :=
  let steps := Rule.trace I.rules
  (steps, I.findConflict (steps.map Rule.conclusion))

/-- Each returned inference has an allowed origin and uses only earlier conclusions. -/
theorem diagnose_step {pre post : List (Inference (σ := σ) E)} {r : Inference (σ := σ) E}
    (h : I.diagnose.1 = pre ++ r :: post) :
    r ∈ I.rules ∧ ∀ a ∈ r.premises, a ∈ pre.map Rule.conclusion :=
  Rule.trace_step I.rules h

/-- Proposition 17.3, the tests succeed exactly for separated quotient records. -/
theorem diagnose_none_iff :
    I.diagnose.2 = none ↔ P.Separated P.closure :=
  (I.findConflict_none_iff I.pairs P.closure I.mem_pairs_iff).trans
    (P.separated_iff_compatible P.closure).symm

/-- Proposition 17.3, failure gives the actual records or values and the finite
derivation of all offending pairs. The obstruction persists in every upper bound. -/
theorem diagnose_some {c : Conflict (σ := σ) E} (h : I.diagnose.2 = some c) :
    c.Genuine P ∧ (∀ a ∈ c.pairs, a ∈ I.diagnose.1.map Rule.conclusion) ∧
    ∀ θ, P.Extends θ → P.Functional θ → ¬ P.Separated θ := by
  obtain ⟨hc, hp⟩ := I.findConflict_sound I.pairs h
  refine ⟨hc, hp, fun θ a b => P.not_separated_of_not_compatible_closure θ a b ?_⟩
  exact hc.not_compatible P.closure (fun z hz => (I.mem_pairs_iff _ _ _).mp (hp z hz))

end SHIGURE.Occurrence.Enumeration
