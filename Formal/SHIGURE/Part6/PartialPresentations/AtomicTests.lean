import Formal.SHIGURE.Part6.PartialPresentations.TermEstimate

/-! # Testing strict arguments in graph expansions (Construction 18.5)

## Implementation notes

An atom is interpreted by existentially binding the values of its
argument terms. Hence absence of even one value refutes the atom.
A binary test inspects both failures before propagating uncertainty,
also when the unknown term is first.
-/

namespace SHIGURE.Observation.Estimate

universe u
variable {α β : Type u}

/-- Test a single argument or an already collected tuple. -/
def test (a : Estimate α) (f : α → Truth) : Truth :=
  match a with
  | .known x => f x
  | .undefined => .no
  | .unknown => .unknown

/-- Compare two arguments, or a tuple and the output term of a graph. -/
def pair (a : Estimate α) (b : Estimate β) (f : α → β → Truth) : Truth :=
  match a, b with
  | .undefined, _ | _, .undefined => .no
  | .known x, .known y => f x y
  | _, _ => .unknown

/-- Realization of a definite unary test under the classical graph expansion. -/
theorem test_sound {a : Estimate α} {f : α → Truth} {p q : α → Prop}
    (ha : a.Correct p) (unique : ∀ x y, p x → p y → x = y)
    (hf : ∀ x, (f x).Allows (q x)) :
    (a.test f).Allows (∃ x, p x ∧ q x) := by
  cases a with
  | undefined =>
    rintro ⟨x, hx, _⟩
    exact ha.2 rfl x hx
  | unknown => trivial
  | known x =>
    have h := ha.1 x rfl
    have e : (∃ y, p y ∧ q y) ↔ q x := by
      refine ⟨?_, fun hx => ⟨x, h, hx⟩⟩
      rintro ⟨y, hy, hq⟩
      exact unique y x hy h ▸ hq
    rw [e]
    exact hf x

/-- Realization of a definite binary test. A missing second argument
still forces failure when the first argument is unknown. -/
theorem pair_sound {a : Estimate α} {b : Estimate β} {f : α → β → Truth}
    {p : α → Prop} {q : β → Prop} {r : α → β → Prop}
    (ha : a.Correct p) (ua : ∀ x y, p x → p y → x = y)
    (hb : b.Correct q) (ub : ∀ x y, q x → q y → x = y)
    (hf : ∀ x y, (f x y).Allows (r x y)) :
    (a.pair b f).Allows (∃ x, p x ∧ ∃ y, q y ∧ r x y) := by
  by_cases he : b = undefined
  · subst b
    have h : a.pair undefined f = .no := by cases a <;> rfl
    rw [h]
    rintro ⟨_, _, y, hy, _⟩
    exact hb.2 rfl y hy
  · have h : a.pair b f = a.test (fun x => b.test (f x)) := by
      cases a <;> cases b <;> first | rfl | contradiction
    rw [h]
    exact test_sound ha ua (fun x => test_sound hb ub (hf x))

open Classical in
/-- Compare actual known values for an equality atom, even on infinite carriers. -/
noncomputable def equal (x y : α) : Truth := if x = y then .yes else .no

/-- A comparison of two concrete values always gives the right classical answer. -/
theorem equal_allows (x y : α) : (equal x y).Allows (x = y) := by
  classical
  unfold equal
  split <;> simp_all

end SHIGURE.Observation.Estimate
