import Formal.SHIGURE.Part6.PartialPresentations.Supervaluation

/-! # Strong Kleene connectives and quantification (Construction 18.5)

## Implementation notes

Quantification tests the existence of a positive witness first and then
unanimous falsity. The universal rule is its dual. This works on arbitrary
sets and fixes the empty cases without choosing a default element.
-/

namespace SHIGURE.Observation.Truth

/-- Negation keeps uncertainty. -/
def neg : Truth → Truth
  | yes => no
  | no => yes
  | unknown => unknown

/-- A single refuted conjunct suffices to refute the pair. -/
def conj : Truth → Truth → Truth
  | no, _ | _, no => no
  | yes, yes => yes
  | _, _ => unknown

/-- Disjunction is dual to conjunction. -/
def disj (a b : Truth) : Truth := (a.neg.conj b.neg).neg

/-- De Morgan equation for reasoning about supervaluation by duality. -/
theorem disj_eq_neg_conj_neg (a b : Truth) : a.disj b = (a.neg.conj b.neg).neg := rfl

/-- Compatibility with classical negation. -/
theorem allows_neg {a : Truth} {p : Prop} (ha : a.Allows p) : a.neg.Allows (¬ p) := by
  cases a <;> simp_all [neg]

/-- Compatibility with classical conjunction. -/
theorem allows_conj {a b : Truth} {p q : Prop} (ha : a.Allows p) (hb : b.Allows q) :
    (a.conj b).Allows (p ∧ q) := by
  cases a <;> cases b <;> simp_all [conj]

/-- Compatibility with classical disjunction. -/
theorem allows_disj {a b : Truth} {p q : Prop} (ha : a.Allows p) (hb : b.Allows q) :
    (a.disj b).Allows (p ∨ q) := by
  simpa only [disj, not_and_or, not_not] using allows_neg (allows_conj (allows_neg ha) (allows_neg hb))

universe u
variable {X : Type u}

open Classical in
/-- Existential quantification, also over empty carriers. -/
noncomputable def any (f : X → Truth) : Truth :=
  if ∃ x, f x = yes then yes else if ∀ x, f x = no then no else unknown

/-- Universal quantification by duality. -/
noncomputable def all (f : X → Truth) : Truth := (any fun x => (f x).neg).neg

/-- A single positive instance decides an existential. -/
theorem any_yes (f : X → Truth) : any f = yes ↔ ∃ x, f x = yes := by
  classical
  unfold any
  split_ifs <;> simp_all

/-- Every instance must be negative to refute an existential. -/
theorem any_no (f : X → Truth) : any f = no ↔ ∀ x, f x = no := by
  classical
  unfold any
  split
  next h =>
    obtain ⟨x, hx⟩ := h
    exact iff_of_false (by decide) (fun hn => by rw [hn] at hx; cases hx)
  next => split_ifs <;> simp_all

/-- An everywhere unknown existential over a nonempty type stays unknown. -/
theorem any_unknown [Nonempty X] (f : X → Truth) (h : ∀ x, f x = unknown) :
    any f = unknown := by
  classical
  simp [any, h]

/-- Pointwise compatibility implies compatibility at an existential. -/
theorem allows_any {f : X → Truth} {p : X → Prop} (h : ∀ x, (f x).Allows (p x)) :
    (any f).Allows (∃ x, p x) := by
  cases he : any f with
  | yes =>
    obtain ⟨x, hx⟩ := (any_yes _).mp he
    exact ⟨x, by simpa [hx] using h x⟩
  | no =>
    rintro ⟨x, hx⟩
    exact (show ¬ p x by simpa [(any_no _).mp he] using h x) hx
  | unknown => trivial

/-- Pointwise compatibility implies compatibility at a universal. -/
theorem allows_all {f : X → Truth} {p : X → Prop} (h : ∀ x, (f x).Allows (p x)) :
    (all f).Allows (∀ x, p x) := by
  simpa only [all, not_exists, not_not] using allows_neg (allows_any fun x => allows_neg (h x))

/-- The two empty quantifier rules hold simultaneously. -/
theorem empty [IsEmpty X] (f : X → Truth) : any f = no ∧ all f = yes := by
  have n (g : X → Truth) : any g = no := (any_no g).mpr isEmptyElim
  rw [all, n, n]
  exact ⟨rfl, rfl⟩

end SHIGURE.Observation.Truth
