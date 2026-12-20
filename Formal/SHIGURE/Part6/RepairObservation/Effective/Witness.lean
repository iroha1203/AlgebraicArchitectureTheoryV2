import Formal.SHIGURE.Part6.RepairObservation.Effective.Anchor
import Formal.SHIGURE.Part6.RepairObservation.Effective.Decision

/-! # Computed indistinguishable inputs at a solvable anchor

Proposition 21.9 and Theorem 21.25, failure of either test.

## Implementation notes

The first point comes from the reference solve. The second is its sum
with a returned generator. These formulas give actual input vectors
without assuming that a solvable point has been supplied externally.
The same selected values may be used in every comparison.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith
universe r j
variable {R : Type r} [CommRing R] [IsDomain R] [DecidableEq R]
variable {n p q k : ℕ} {J : Type j} [LinearOrder J]
variable (P : Data R n p q k) (σ : Strategy R) (O : Rows R J n) (S : Finset J)

/-- A computed decision witness consists of a solvable point and a
direction making the new input insoluble. -/
def decisionWitness : Option ((Fin n → R) × (Fin n → R)) :=
  (P.anchor σ).bind fun a => (P.decisionFailure σ O S).map (fun u => (a.1, u))

/-- The two inputs have the same selected replies and opposite decisions. -/
theorem decisionWitness_some {v u} (h : P.decisionWitness σ O S = some (v, u)) :
    v ∈ P.F ∧ v + u ∈ P.F ∧ O.Matches S (O.A *ᵥ v) (v + u) ∧
      P.E.Solvable v ∧ ¬ P.E.Solvable (v + u) := by
  obtain ⟨a, ha, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp hm
  cases he
  obtain ⟨hs, hn⟩ := P.decisionFailure_some σ O S hw
  have hf := (P.anchor_some σ ha).1
  have hv := P.anchor_solvable σ ha
  obtain ⟨hg, hy⟩ := P.add_hidden O S hf hs
  refine ⟨hf, hg, hy, hv, ?_⟩
  rwa [P.E.solvable_iff, P.E.obstruction_at hv, P.E.direction_eq_zero]

/-- For numerical output, a failing direction changes the right hand side. -/
def numericalWitness : Option ((Fin n → R) × (Fin n → R)) :=
  (P.anchor σ).bind fun a => (P.numericalFailure σ O S).map (fun u => (a.1, u))

/-- Both points agree on all selected readings and cannot share even
an option-valued valid result. -/
theorem numericalWitness_some {v u} (h : P.numericalWitness σ O S = some (v, u)) :
    v ∈ P.F ∧ v + u ∈ P.F ∧ O.Matches S (O.A *ᵥ v) (v + u) ∧
      P.E.Solvable v ∧ ¬ ∃ z, P.E.Valid v z ∧ P.E.Valid (v + u) z := by
  obtain ⟨a, ha, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp hm
  cases he
  obtain ⟨hs, hn⟩ := P.numericalFailure_some σ O S hw
  have hf := (P.anchor_some σ ha).1
  have hv := P.anchor_solvable σ ha
  obtain ⟨hg, hy⟩ := P.add_hidden O S hf hs
  refine ⟨hf, hg, hy, hv, ?_⟩
  rintro ⟨z, hx, hz⟩
  have e := P.E.rhs_eq_of_valid hv hx hz
  rw [P.E.rhs_add] at e
  exact hn (add_left_cancel (e.symm.trans (add_zero _).symm))

/-- Both successful searches are enough to compute the decision witness. -/
theorem decisionWitness_of_results {a u} (ha : P.anchor σ = some a)
    (hu : P.decisionFailure σ O S = some u) :
    P.decisionWitness σ O S = some (a.1, u) := by
  simp [decisionWitness, ha, hu]

omit [IsDomain R] in
/-- Both successful searches are enough to compute the numerical witness. -/
theorem numericalWitness_of_results {a u} (ha : P.anchor σ = some a)
    (hu : P.numericalFailure σ O S = some u) :
    P.numericalWitness σ O S = some (a.1, u) := by
  simp [numericalWitness, ha, hu]

end SHIGURE.Correction.Effective.Data
