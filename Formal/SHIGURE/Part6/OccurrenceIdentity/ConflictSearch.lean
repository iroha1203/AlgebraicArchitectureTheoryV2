import Mathlib.Data.Sigma.Basic
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteRecords

/-! # Conflict search in Proposition 17.3

## Implementation notes

The search retains the endpoints of a failed test of Theorem 17.2. A Boolean
alone would lose the roots needed for tracing the derivation back to requests.
We enumerate each table separately so row types agree without a comparison of
table names. A nullary signed conflict has no premises and succeeds immediately
when tested, including on an empty list of computed pairs.
-/

namespace SHIGURE.Occurrence

universe u

/-- Possible endpoints of a derivation in Proposition 17.3, before testing the pairs. -/
inductive Conflict {σ : Signature.{u}} (E : σ.SortType → Type u) where
  /-- Two values at a single sort, ordered as in the computed pair. -/
  | fixed (s : σ.SortType) (x y : E s)
  /-- Rows in the same table, positive first. -/
  | signed (t : Table σ) (x y : Assignment E t.context)

variable {σ : Signature.{u}} {E : σ.SortType → Type u} {P : System (σ := σ) E}

namespace Conflict

/-- Pairs to trace in a derivation of the proposed conflict in Proposition 17.3. -/
def pairs : Conflict (σ := σ) E → List (Pair (σ := σ) E)
  | .fixed s x y => [⟨s, x, y⟩]
  | .signed _ x y => coordinates x y

/-- Input-side requirements of Theorem 17.2, independent of the computed relation. -/
def Genuine (c : Conflict (σ := σ) E) (P : System (σ := σ) E) : Prop :=
  match c with
  | .fixed s x y => s ∈ P.fixed ∧ x ≠ y
  | .signed t x y => x ∈ P.rows true t ∧ y ∈ P.rows false t

/-- A genuine conflict refutes compatibility for every family containing its pairs. -/
theorem Genuine.not_compatible {c : Conflict (σ := σ) E} (hc : c.Genuine P)
    (θ : ∀ s, Setoid (E s)) (h : ∀ a ∈ c.pairs, (θ a.1).r a.2.1 a.2.2) :
    ¬ P.Compatible θ := by
  intro hθ
  cases c with
  | fixed s x y => exact hc.2 (hθ.1 s hc.1 x y (h ⟨s, x, y⟩ (.head _)))
  | signed t x y => exact hθ.2 t x y hc.1 hc.2 ((coordinates_related θ x y).mp h)

end Conflict

namespace Enumeration

variable (I : Enumeration P) [∀ s, DecidableEq (E s)]

/-- All candidate conflicts from the finite data of Proposition 17.3.
Only tables with a positive row need to occur in the active list. -/
private def candidates : List (Conflict (σ := σ) E) :=
  (I.fixed.flatMap fun s => (I.values s).flatMap fun x =>
    ((I.values s).filter fun y => decide (x ≠ y)).map (Conflict.fixed s x)) ++
  (I.active.flatMap fun t => (I.rows true t).flatMap fun x =>
    (I.rows false t).map (Conflict.signed t x))

/-- The enumeration covers exactly the input-side requirements, even with duplicates. -/
private theorem mem_candidates_iff (c : Conflict (σ := σ) E) :
    c ∈ I.candidates ↔ c.Genuine P := by
  simp only [candidates, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro (⟨s, hs, x, _, y, ⟨_, hxy⟩, rfl⟩ | ⟨t, _, x, hx, y, hy, rfl⟩)
    · exact ⟨(I.mem_fixed s).mp hs, hxy⟩
    · exact ⟨(I.mem_rows true t x).mp hx, (I.mem_rows false t y).mp hy⟩
  · intro hc
    cases c with
    | fixed s x y =>
      exact .inl ⟨s, (I.mem_fixed s).mpr hc.1, x, I.mem_values s x,
        y, ⟨I.mem_values s y, hc.2⟩, rfl⟩
    | signed t x y =>
      exact .inr ⟨t, I.mem_active t x hc.1, x, (I.mem_rows true t x).mpr hc.1,
        y, (I.mem_rows false t y).mpr hc.2, rfl⟩

variable [DecidableEq σ.SortType] (L : List (Pair (σ := σ) E))

/-- Test both conditions of Theorem 17.2 on a finite relation and return the first failure. -/
def findConflict : Option (Conflict (σ := σ) E) :=
  I.candidates.find? fun c => c.pairs.all fun a => decide (a ∈ L)

/-- Proposition 17.3, every returned endpoint uses actual input data and computed pairs. -/
theorem findConflict_sound {c : Conflict (σ := σ) E} (h : I.findConflict L = some c) :
    c.Genuine P ∧ ∀ a ∈ c.pairs, a ∈ L := by
  unfold findConflict at h
  refine ⟨(I.mem_candidates_iff c).mp (List.mem_of_find?_eq_some h), ?_⟩
  simpa only [List.all_eq_true, decide_eq_true_eq] using List.find?_some h

/-- Proposition 17.3, correctness of a negative search result when the computed list
represents the given family. This applies in particular to the saturated list. -/
theorem findConflict_none_iff (θ : ∀ s, Setoid (E s))
    (hL : ∀ s x y, ⟨s, x, y⟩ ∈ L ↔ (θ s).r x y) :
    I.findConflict L = none ↔ P.Compatible θ := by
  simp only [findConflict, List.find?_eq_none, I.mem_candidates_iff, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h
    constructor
    · intro s hs x y hxy
      by_contra hne
      apply h (.fixed s x y) ⟨hs, hne⟩
      simpa only [Conflict.pairs, List.forall_mem_singleton] using (hL s x y).mpr hxy
    · intro t x y hx hy hxy
      apply h (.signed t x y) ⟨hx, hy⟩
      intro a ha
      exact (hL _ _ _).mpr ((coordinates_related θ x y).mpr hxy a ha)
  · intro hθ c hc h
    exact hc.not_compatible θ (fun a ha => (hL _ _ _).mp (h a ha)) hθ

end Enumeration
end SHIGURE.Occurrence
