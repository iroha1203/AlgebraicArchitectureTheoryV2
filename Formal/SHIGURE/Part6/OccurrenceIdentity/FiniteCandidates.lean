import Mathlib.Data.List.Dedup
import Mathlib.Data.Setoid.Basic
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteRecords

/-! # Enumerating and comparing identifications in Proposition 17.8

## Implementation notes

On each sort we build partitions by extending a representative map. A new
occurrence can start a class or join any existing class. Taking kernels avoids
enumerating arbitrary binary relations and filtering for transitivity. The
identity map supplies the empty partition even on an empty sort.

Candidates carry a decision procedure for each relation so subsequent checks
can use the setoids directly. The greatest-element test runs on any list,
in particular the list left after all checks in Definition 17.4.
-/

namespace SHIGURE.Occurrence

universe u

/-- The input to the individual tests of Proposition 17.8, before testing soundness. -/
structure Candidate {σ : Signature.{u}} (E : σ.SortType → Type u) where
  /-- One partition per sort. -/
  family : ∀ s, Setoid (E s)
  /-- Effective membership in each equivalence relation. -/
  decideRel : ∀ s, DecidableRel (family s).r

variable {σ : Signature.{u}} {E : σ.SortType → Type u} {P : System (σ := σ) E}

/-- The decision procedures in a candidate add no mathematical distinctions. -/
@[ext] theorem Candidate.ext {a b : Candidate (σ := σ) E} (h : a.family = b.family) : a = b := by
  cases a
  cases b
  cases h
  congr 1
  exact Subsingleton.elim _ _

namespace Enumeration

open Function

section Partitions

variable {α : Type u} [DecidableEq α]

/-- Extend partitions of the tail using the distinct labels already assigned there. -/
private def representatives : List α → List (α → α)
  | [] => [id]
  | x :: xs => (representatives xs).flatMap fun f =>
      (x :: (xs.map f).dedup).map (update f x)

/-- In the inductive construction choose the label for the new occurrence from
its class in the tail, using the occurrence itself when that class is new. -/
private theorem label_exists (θ : Setoid α) (x : α) (xs : List α) (f : α → α)
    (hx : x ∉ xs) (hf : ∀ y ∈ xs, f y ∈ xs)
    (hθ : ∀ y ∈ xs, ∀ z ∈ xs, f y = f z ↔ θ.r y z) :
    ∃ a ∈ x :: (xs.map f).dedup, a ∈ x :: xs ∧ ∀ y ∈ xs, a = f y ↔ θ.r x y := by
  by_cases h : ∃ z ∈ xs, θ.r x z
  · obtain ⟨z, hz, hxz⟩ := h
    refine ⟨f z, .tail _ (List.mem_dedup.mpr (List.mem_map_of_mem hz)),
      .tail _ (hf z hz), fun y hy => ?_⟩
    rw [hθ z hz y hy]
    exact ⟨θ.trans hxz, θ.trans (θ.symm hxz)⟩
  · refine ⟨x, .head _, .head _, fun y hy => ?_⟩
    exact ⟨fun he => False.elim (hx (he ▸ hf y hy)), fun hxy => False.elim (h ⟨y, hy, hxy⟩)⟩

/-- Every partition restricts to the kernel of one of the constructed maps.
The image invariant ensures that a new singleton receives a fresh label. -/
private theorem representatives_complete (θ : Setoid α) (xs : List α) (hn : xs.Nodup) :
    ∃ f ∈ representatives xs, (∀ y ∈ xs, f y ∈ xs) ∧
      ∀ y ∈ xs, ∀ z ∈ xs, f y = f z ↔ θ.r y z := by
  induction xs with
  | nil => exact ⟨id, .head _, by simp⟩
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp hn
    obtain ⟨f, hf, hi, hθ⟩ := ih hs
    obtain ⟨a, ha, hax, h⟩ := label_exists θ x xs f hx hi hθ
    have hu (y) (hy : y ∈ xs) : update f x a y = f y :=
      update_of_ne (fun e : y = x => hx (e ▸ hy)) _ _
    refine ⟨update f x a, List.mem_flatMap.mpr ⟨f, hf, List.mem_map_of_mem ha⟩, ?_, ?_⟩
    · rw [List.forall_mem_cons, update_self]
      exact ⟨hax, fun y hy => by rw [hu y hy]; exact .tail _ (hi y hy)⟩
    · simp only [List.forall_mem_cons, update_self]
      refine ⟨⟨iff_of_true trivial (θ.refl x), fun y hy => ?_⟩, fun y hy => ⟨?_, fun z hz => ?_⟩⟩
      · rw [hu y hy, h y hy]
      · rw [hu y hy, eq_comm, h y hy]
        exact ⟨θ.symm, θ.symm⟩
      · rw [hu y hy, hu z hz, hθ y hy z hz]

end Partitions

variable (I : Enumeration P) [DecidableEq σ.SortType] [∀ s, DecidableEq (E s)]

/-- Cartesian product of per-sort partitions. The default on unvisited sorts
allows the construction to proceed without assuming an inhabited carrier. -/
private def labelings : List σ.SortType → List (∀ s, E s → E s)
  | [] => [fun _ => id]
  | s :: ss => (labelings ss).flatMap fun f =>
      (representatives (I.values s).dedup).map (update f s)

/-- The representative maps can realize any family simultaneously on the given sorts. -/
private theorem labelings_complete (θ : ∀ s, Setoid (E s)) (ss : List σ.SortType) :
    ∃ f ∈ I.labelings ss, ∀ s ∈ ss, Setoid.ker (f s) = θ s := by
  induction ss with
  | nil => exact ⟨fun _ => id, .head _, by simp⟩
  | cons s ss ih =>
    obtain ⟨f, hf, h⟩ := ih
    obtain ⟨g, hg, _, hgθ⟩ := representatives_complete (θ s) _ (List.nodup_dedup (I.values s))
    refine ⟨update f s g, List.mem_flatMap.mpr ⟨f, hf, List.mem_map_of_mem hg⟩, fun t ht => ?_⟩
    by_cases he : t = s
    · subst t
      rw [update_self]
      exact Setoid.ext fun x y => hgθ x (List.mem_dedup.mpr (I.mem_values s x)) y
        (List.mem_dedup.mpr (I.mem_values s y))
    · rw [update_of_ne he]
      exact h t ((List.mem_cons.mp ht).resolve_left he)

/-- Enumerate the kernels, comparing labels for effective membership in each class. -/
def allCandidates : List (Candidate (σ := σ) E) :=
  (I.labelings I.sorts.dedup).map fun (f : ∀ s, E s → E s) =>
    ⟨fun s => Setoid.ker (f s), fun (s) (x y : E s) => decEq (f s x) (f s y)⟩

/-- Each enumerated candidate is the kernel of an endomap in every sort, so
the partition search produces only equivalence relations. -/
theorem allCandidates_sound {c : Candidate (σ := σ) E} (h : c ∈ I.allCandidates) :
    ∃ f : ∀ s, E s → E s, ∀ s x y, (c.family s).r x y ↔ f s x = f s y := by
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp h
  exact ⟨f, fun _ _ _ => Iff.rfl⟩

/-- Proposition 17.8, completeness for arbitrary setoids, with no input decider for them. -/
theorem allCandidates_complete (θ : ∀ s, Setoid (E s)) :
    ∃ c ∈ I.allCandidates, c.family = θ := by
  obtain ⟨f, hf, h⟩ := I.labelings_complete θ I.sorts.dedup
  exact ⟨_, List.mem_map_of_mem hf, funext fun s => h s (List.mem_dedup.mpr (I.mem_sorts s))⟩

/-- Exhaustiveness also holds for a candidate with its own membership algorithm. -/
theorem mem_allCandidates (c : Candidate (σ := σ) E) : c ∈ I.allCandidates := by
  obtain ⟨d, hd, h⟩ := I.allCandidates_complete c.family
  exact Candidate.ext h ▸ hd

omit [DecidableEq σ.SortType] [∀ s, DecidableEq (E s)]
/-- Checking inclusion on the enumerated pairs suffices for the pointwise order. -/
theorem le_iff (a b : Candidate (σ := σ) E) :
    a.family ≤ b.family ↔ ∀ s ∈ I.sorts, ∀ x ∈ I.values s, ∀ y ∈ I.values s,
      (a.family s).r x y → (b.family s).r x y :=
  ⟨fun h s _ _ _ _ _ hxy => h s hxy,
    fun h s x y => h s (I.mem_sorts s) x (I.mem_values s x) y (I.mem_values s y)⟩

/-- Decide the inclusion used to identify a coarsest family in Proposition 17.8. -/
def decideLE (a b : Candidate (σ := σ) E) : Decidable (a.family ≤ b.family) :=
  letI := a.decideRel
  letI := b.decideRel
  decidable_of_iff _ (I.le_iff a b).symm

variable (cs : List (Candidate (σ := σ) E))

/-- Test the candidates in order and return the first that contains every family. -/
def greatest : Option (Candidate (σ := σ) E) :=
  cs.find? fun c => cs.all fun d => @decide _ (I.decideLE d c)

/-- The successful search selects a member above every candidate in the list. -/
theorem greatest_some {c : Candidate (σ := σ) E} (h : I.greatest cs = some c) :
    c ∈ cs ∧ ∀ d ∈ cs, d.family ≤ c.family := by
  unfold greatest at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa only [List.all_eq_true, decide_eq_true_eq] using List.find?_some h

/-- Failure of the search excludes a coarsest member, including for an empty list. -/
theorem greatest_none_iff :
    I.greatest cs = none ↔ ¬ ∃ c ∈ cs, ∀ d ∈ cs, d.family ≤ c.family := by
  simp only [greatest, List.find?_eq_none, List.all_eq_true, decide_eq_true_eq,
    not_exists, not_and]

end Enumeration
end SHIGURE.Occurrence
