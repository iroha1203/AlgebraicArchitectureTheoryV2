import Formal.SHIGURE.Part1.Laws

/-! # Supervaluation on a completion family (Definition 18.4)

## Implementation notes

The outer Option records consistency separately from the three truth
values. The input family can be restricted to the antecedent of a Law
without inventing a value for an empty restriction. This definition is
semantic, including for infinite carriers. The affine test of Proposition
18.9 will compute the same answer from finite data.
-/

namespace SHIGURE.Observation

universe u
variable {W : Type u}

/-- Truth, falsity and uncertainty in (18.2). -/
inductive Truth
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

/-- The possible Boolean truth of an assertion at a single completion. -/
def Truth.Allows : Truth → Prop → Prop
  | .yes, p => p
  | .no, p => ¬ p
  | .unknown, _ => True

/-- A positive answer requires truth. -/
@[simp] theorem Truth.yes_iff (p : Prop) : Truth.yes.Allows p ↔ p := Iff.rfl

/-- A negative answer requires falsity. -/
@[simp] theorem Truth.no_iff (p : Prop) : Truth.no.Allows p ↔ ¬ p := Iff.rfl

/-- Either classical outcome is compatible with uncertainty. -/
@[simp] theorem Truth.unknown_allows (p : Prop) : Truth.unknown.Allows p := trivial

open Classical in
/-- Equation (18.2), extended by a separate inconsistency result. -/
noncomputable def value (S : Set W) (p : W → Prop) : Option Truth :=
  if S.Nonempty then
    if ∀ w ∈ S, p w then some .yes
    else if ∀ w ∈ S, ¬ p w then some .no
    else some .unknown
  else none

/-- Only the empty family produces inconsistency. -/
theorem value_none (S : Set W) (p : W → Prop) : value S p = none ↔ ¬ S.Nonempty := by
  classical
  unfold value
  split_ifs <;> simp_all

/-- All completions satisfy the assertion. -/
theorem value_yes {S : Set W} (h : S.Nonempty) (p : W → Prop) :
    value S p = some .yes ↔ ∀ w ∈ S, p w := by
  classical
  rw [value, if_pos h]
  split_ifs <;> simp_all

/-- All completions refute the assertion. -/
theorem value_no {S : Set W} (h : S.Nonempty) (p : W → Prop) :
    value S p = some .no ↔ ∀ w ∈ S, ¬ p w := by
  classical
  rw [value, if_pos h]
  split
  next ha =>
    obtain ⟨w, hw⟩ := h
    exact iff_of_false (by decide) (fun hn => hn w hw (ha w hw))
  next => split_ifs <;> simp_all

/-- An unknown result contains both a witness and a counterexample. -/
theorem value_unknown {S : Set W} (h : S.Nonempty) (p : W → Prop) :
    value S p = some .unknown ↔ (∃ w ∈ S, p w) ∧ ∃ w ∈ S, ¬ p w := by
  classical
  have e : value S p = some .unknown ↔
      value S p ≠ some .no ∧ value S p ≠ some .yes := by
    cases hv : value S p with
    | none => exact ((value_none _ _).mp hv h).elim
    | some t => cases t <;> decide
  rw [e, ne_eq, value_no h, ne_eq, value_yes h]
  simp

/-- A specified classical instance is compatible with the family's result. -/
theorem value_allows {S : Set W} {p : W → Prop} {w} (hw : w ∈ S) {t}
    (ht : value S p = some t) : t.Allows (p w) := by
  cases t with
  | yes => exact (value_yes ⟨w, hw⟩ p).mp ht w hw
  | no => exact (value_no ⟨w, hw⟩ p).mp ht w hw
  | unknown => trivial

/-- Transfer the two conclusive strong Kleene answers to supervaluation. -/
theorem value_of_allows {S : Set W} (h : S.Nonempty) {p : W → Prop} {t : Truth}
    (ht : t ≠ .unknown) (he : ∀ w ∈ S, t.Allows (p w)) : value S p = some t := by
  cases t with
  | yes => exact (value_yes h p).mpr he
  | no => exact (value_no h p).mpr he
  | unknown => exact (ht rfl).elim

end SHIGURE.Observation
