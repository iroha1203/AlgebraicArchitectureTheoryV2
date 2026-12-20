import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Rows
import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Minimum

/-! # Fixed query trees and two-row counterexamples

## Implementation notes

On empty or entirely infeasible input the procedure from Proposition
21.9(5) consists of a single terminal response. Otherwise we use the
ordered search. For the two linear output problems, any common answer
identifies the sets of admissible answers at both rows. This turns a
refutation of one canonical answer into two indistinguishable inputs
with disjoint sets of outputs.
-/

namespace SHIGURE.Query.Enumeration

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}

/-- Proposition 21.9(5). An explicit pair of inputs or a schedule and a rule. -/
abbrev Result (U : Type u) {J : Type v} (A : J → Type w) (Z : Type z) :=
  (U × U) ⊕ (List J × Rule A Z)

/-- The full specification of the output. The negative case includes
the impossibility of all correct adaptive procedures. The positive case
includes exact static optimality and an actual oracle evaluation. -/
def Certified [DecidableEq J] (q : ∀ j, U → A j) (valid : U → Z → Prop) :
    Result U A Z → Prop
  | .inl (x, y) =>
    (∀ j, q j x = q j y) ∧ (¬ ∃ z, valid x z ∧ valid y z) ∧
      (¬ ∃ r, Correct q valid r) ∧ staticCount q valid = ⊤
  | .inr (js, r) =>
    Correct q valid r ∧ js.Nodup ∧ Selects (observe q (js.toFinset : Set J)) valid ∧
      staticCount q valid = js.length ∧ worstCount q r = js.length ∧
        ∀ x, ∃ z, Runs q r x [] js z ∧
          execute r (fun j => q j x) [] js.length = some z ∧ valid x z

/-- A tree consisting of a single answer leaf. -/
def stop (z : Z) : Rule A Z := fun _ => some (.inr z)

variable [DecidableEq J] {q : ∀ j, U → A j} {valid : U → Z → Prop}

/-- A common response suffices for both degenerate cases. -/
theorem certified_stop (q : ∀ j, U → A j) (z : Z) (good : ∀ x, valid x z) :
    Certified q valid (.inr ([], stop z)) := by
  have run (x : U) : Runs q (stop z) x [] [] z := .stop rfl
  have sel : Selects (observe q (([] : List J).toFinset : Set J)) valid :=
    (selects_iff_common _ _).mpr fun _ => ⟨z, fun y _ => good y⟩
  refine ⟨fun x => ⟨[], z, run x, good x⟩, List.nodup_nil, sel, ?_, ?_,
    fun x => ⟨z, run x, (run x).execute_eq le_rfl, good x⟩⟩
  · unfold staticCount
    have bound := minCount_le (P := fun t : Finset J =>
      Selects (observe q (t : Set J)) valid) (s := ([] : List J).toFinset) sel
    exact bot_unique bound
  · apply bot_unique
    exact worstCount_le_iff.mpr fun x _ _ h => ((h.unique (run x)).1) ▸ le_rfl

/-- A separating pair of rows is a certificate for all query strategies. -/
theorem certified_pair {x y : U} (agree : ∀ j, q j x = q j y)
    (bad : ¬ ∃ z, valid x z ∧ valid y z) :
    Certified q valid (.inl (x, y)) := by
  refine ⟨agree, bad, no_correct_of_indistinguishable agree
    (fun z hx hy => bad ⟨z, hx, hy⟩), ?_⟩
  apply minCount_eq_top_iff.mpr
  rintro ⟨s, sel⟩
  obtain ⟨z, hz⟩ := (selects_iff_common _ _).mp sel x
  exact bad ⟨z, hz x rfl, hz y (observe_eq_iff.mpr fun j _ => agree j)⟩
variable [∀ j, DecidableEq (A j)] {cols : List J} {us : List U} {zs : List Z}

/-- Proposition 21.9(5). Restrict a failed table search to one
counterexample, using a computed answer for the first input. -/
def tree (q : ∀ j, U → A j) (valid : U → Z → Prop) [∀ x, DecidablePred (valid x)]
    (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs)
    (pick : U → Z) : Result U A Z :=
  match solve q valid columns rows all with
  | .inl (x, f) => .inl (x, (f (pick x)).getD x)
  | .inr p => .inr p

/-- Correctness of the pair-producing search. Its fallback in the
failure branch is unreachable because every candidate is refuted. -/
theorem tree_certified (q : ∀ j, U → A j) (valid : U → Z → Prop)
    [∀ x, DecidablePred (valid x)] (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us)
    (all : ∀ z, z ∈ zs) (pick : U → Z)
    (share : ∀ x y z, valid x z → valid y z → valid y (pick x)) :
    Certified q valid (tree q valid columns rows all pick) := by
  unfold tree
  cases e : solve q valid columns rows all with
  | inl p =>
    obtain ⟨x, f⟩ := p
    obtain ⟨y, eq, agree, bad⟩ := (solve_negative e).2 (pick x)
    change Certified q valid (.inl (x, (f (pick x)).getD x))
    rw [eq]
    exact certified_pair agree fun ⟨z, hx, hy⟩ => bad (share x y z hx hy)
  | inr p =>
    obtain ⟨js, r⟩ := p
    obtain ⟨correct, nodup, sel, _⟩ := solve_positive e
    exact ⟨correct, nodup, sel, solve_staticCount e, solve_worstCount e, solve_runs e⟩

/-- Proposition 21.9(5). Perform the zero-query cases first, before
enumerating query subsets on a fiber with a soluble point. -/
def planFor (q : ∀ j, U → A j) (valid : U → Z → Prop) [∀ x, DecidablePred (valid x)]
    (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs)
    (pick : U → Z) (failure : Z) : Status U → Result U A Z
  | .empty | .insoluble => .inr ([], stop failure)
  | .base _ => tree q valid columns rows all pick

/-- The same specification includes the preprocessing on degenerate inputs. -/
theorem planFor_certified (q : ∀ j, U → A j) (valid : U → Z → Prop)
    [∀ x, DecidablePred (valid x)] (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us)
    (all : ∀ z, z ∈ zs) (pick : U → Z) (failure : Z) (status : Status U)
    (empty : status = .empty → IsEmpty U)
    (negative : status = .insoluble → ∀ x, valid x failure)
    (share : ∀ x y z, valid x z → valid y z → valid y (pick x)) :
    Certified q valid (planFor q valid columns rows all pick failure status) := by
  cases status with
  | empty => exact certified_stop q failure fun x => ((empty rfl).false x).elim
  | insoluble => exact certified_stop q failure (negative rfl)
  | base x => exact tree_certified q valid columns rows all pick share

end SHIGURE.Query.Enumeration
