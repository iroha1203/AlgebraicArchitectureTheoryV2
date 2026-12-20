import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Plan
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Replay

/-! # From static selection to correct rules

## Implementation notes

Theorem 20.4 uses the actual observation image. We first compare its
fibers to the histories of a fixed schedule and apply the chosen decoder
only to realizable records. This handles even empty input and output
types. The set-theoretic upper bound uses an arbitrary order on the
finite set. Finite-table algorithms can instead use `plan` directly with
their own ordered list and computable decoder.
-/

namespace SHIGURE.Query.Decision

universe u v w z b
variable {J : Type v} {A : J → Type w} {U : Type u} {Z : Type z} {B : Type b}
variable {q : ∀ j : J, U → A j} {valid : U → Z → Prop}

/-- §20.3. Static selection amounts to a common output on the fiber
through each actual input. -/
theorem selects_iff_common (o : U → B) (valid : U → Z → Prop) :
    Selects o valid ↔ ∀ x, ∃ z, ∀ y, o x = o y → valid y z := by
  rw [selects_iff]
  constructor
  · intro h x
    obtain ⟨z, hz⟩ := h (Set.rangeFactorization o x)
    exact ⟨z, fun y e => hz y e.symm⟩
  · rintro h ⟨_, x, rfl⟩
    obtain ⟨z, hz⟩ := h x
    exact ⟨z, fun y e => hz y e.symm⟩

/-- API for strengthening a static observation, preserving its decoder
on each refined fiber. -/
theorem selects_mono {s t : Set J} (h : Selects (observe q s) valid) (st : s ⊆ t) :
    Selects (observe q t) valid := by
  apply (selects_iff_common _ _).mpr
  intro x
  obtain ⟨z, hz⟩ := (selects_iff_common _ _).mp h x
  exact ⟨z, fun y e => hz y (observe_eq_iff.mpr fun j hj =>
    observe_eq_iff.mp e j (st hj))⟩

/-- API for §21.14. The same static decoder is correct for any enlarged
validity relation, regardless of how its outputs are represented. -/
theorem selects_mono_valid {o : U → B} {valid' : U → Z → Prop}
    (h : Selects o valid) (hp : ∀ x z, valid x z → valid' x z) :
    Selects o valid' := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun x => hp x _ (hg x)⟩

/-- API identifying product observation fibers with fixed schedule records. -/
theorem record_toList_eq_iff {s : Finset J} {x y : U} :
    record q x s.toList = record q y s.toList ↔
      observe q (s : Set J) x = observe q s y := by
  simp only [record_eq_iff, observe_eq_iff, Finset.mem_toList, Finset.mem_coe]

/-- §§20.4, 21.4. Static sufficiency gives a rule running through every
selected index once, in the same order on every input. -/
theorem exists_rule_of_selects {s : Finset J} (hs : Selects (observe q (s : Set J)) valid) :
    ∃ r, ∀ x, ∃ z, Runs q r x [] s.toList z ∧ valid x z := by
  classical
  let o := fun x => record q x s.toList
  have h : Selects o valid := by
    apply (selects_iff_common _ _).mpr
    intro x
    obtain ⟨z, hz⟩ := (selects_iff_common _ _).mp hs x
    exact ⟨z, fun y e => hz y (record_toList_eq_iff.mp e)⟩
  obtain ⟨g, hg⟩ := h
  let finish : History A → Option Z := fun a =>
    if ha : a ∈ Set.range o then some (g ⟨a, ha⟩) else none
  refine ⟨plan s.toList finish, fun x => ⟨_, runs_plan ?_, hg x⟩⟩
  exact dif_pos (show o x ∈ Set.range o from ⟨x, rfl⟩)

/-- §§20.4, 21.4. When one reference fiber forces the condition `P` and
`P` suffices everywhere, finite termination is equivalent to the existence
of a finite set satisfying `P`. No uniform stopping bound is assumed. -/
theorem exists_correct_iff (q : ∀ j : J, U → A j) (valid : U → Z → Prop)
    (x : U) (P : Finset J → Prop)
    (lower : ∀ (s : Finset J) t, (∀ y, observe q (s : Set J) x = observe q s y →
      valid y t) → P s)
    (upper : ∀ s, P s → Selects (observe q s) valid) :
    (∃ r, Correct q valid r) ↔ ∃ s, P s := by
  classical
  constructor
  · rintro ⟨r, hc⟩
    obtain ⟨js, z, e, _⟩ := hc x
    exact ⟨js.toFinset, hc.forces e P lower⟩
  · rintro ⟨s, hs⟩
    obtain ⟨r, h⟩ := exists_rule_of_selects (s := s) (upper s hs)
    refine ⟨r, fun y => ?_⟩
    obtain ⟨z, hz⟩ := h y
    exact ⟨_, z, hz⟩

end SHIGURE.Query.Decision
