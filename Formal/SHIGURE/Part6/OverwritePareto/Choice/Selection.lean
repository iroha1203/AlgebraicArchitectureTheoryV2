import Formal.SHIGURE.Part6.OverwritePareto.Choice.Validity

/-! # Choosing one concrete replacement for a list of inputs

## Implementation notes

The second class of Theorem 21.34 fixes the actual edge set and uses
one simultaneous equation system for all the candidates of a fiber.
The interface below isolates this subroutine. The field and integer
implementations are constructed by stacking the input equations. The
failure answer is handled by a separate test on singleton systems,
since failure of a simultaneous system alone cannot justify it.
-/

namespace SHIGURE.Overwrite.Choice

universe u e v
variable {U : Type u} {E : Type e} {V : E → Type v}

/-- Theorem 21.34(2). The simultaneous equation solver for a fixed
choice of edges. The list of input rows can be empty. -/
structure SystemSolver (law : ∀ k, U → V k → Prop) where
  /-- Compute a single coefficient vector for the entire input list. -/
  solve : ∀ k, List U → Option (V k)
  /-- Failure excludes every common vector and detects every empty solution set. -/
  none_iff : ∀ k xs, solve k xs = none ↔ ¬ ∃ a, ∀ x ∈ xs, law k x a
  /-- A returned vector satisfies the law on all listed rows. -/
  sound : ∀ k xs a, solve k xs = some a → ∀ x ∈ xs, law k x a

variable {law : ∀ k, U → V k → Prop} (d : SystemSolver law)

/-- Theorem 21.34(2). Search through the actual permitted edge sets
and return the first with a common solution, together with that solution. -/
def repair (ks : List E) (xs : List U) : Option (Sigma V) :=
  ks.findSome? (fun k => (d.solve k xs).map (Sigma.mk k))

/-- Theorem 21.34(2). Test impossibility at every input separately.
Otherwise try to construct a common repair. The outer failure means no
shared output exists, while `some none` is an actual shared answer. -/
def choose (ks : List E) (xs : List U) : Option (Output V) :=
  if xs.all (fun x => (repair d ks [x]).isNone) then some none
  else (repair d ks xs).map some

variable [Preorder E] {s : E} {ks : List E} {xs : List U}
variable (allowed : ∀ k, k ∈ ks ↔ k ≤ s)

include allowed in
/-- API for the absence of a common concrete repair. -/
theorem repair_none_iff :
    repair d ks xs = none ↔ ¬ ∃ k, k ≤ s ∧ ∃ a, ∀ x ∈ xs, law k x a := by
  simp only [repair, List.findSome?_eq_none_iff, Option.map_eq_none_iff,
    allowed, d.none_iff]
  exact ⟨fun h ⟨k, hk, ha⟩ => h k hk ha, fun h k hk ha => h ⟨k, hk, ha⟩⟩

include allowed in
/-- Theorem 21.34(2). The very same pair is valid on each input row. -/
theorem repair_some {r : Sigma V} (h : repair d ks xs = some r) :
    ∀ x ∈ xs, valid law s x (some r) := by
  obtain ⟨k, hk, he⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp he
  exact fun x hx => valid_some.mpr ⟨(allowed k).mp hk, d.sound k xs a ha x hx⟩

include allowed in
/-- A single-row test returns no repair precisely at an unsolvable input. -/
theorem repair_singleton (x : U) :
    repair d ks [x] = none ↔ x ∉ solv law s := by
  rw [repair_none_iff d allowed, mem_solv]
  simp

include allowed in
/-- The test for the failure answer recognizes exactly the fibers on
which all rows are unsolvable. -/
theorem all_unsolvable_iff :
    xs.all (fun x => (repair d ks [x]).isNone) = true ↔
      ∀ x ∈ xs, x ∉ solv law s := by
  simp only [List.all_eq_true, Option.isNone_iff_eq_none, repair_singleton d allowed]

include allowed in
/-- Theorem 21.34(2). The common answer, including a possible failure
answer, passes the original validity test on every row. -/
theorem choose_some {z : Output V} (h : choose d ks xs = some z) :
    ∀ x ∈ xs, valid law s x z := by
  rw [choose] at h
  split at h
  · rename_i yes
    cases h
    exact (all_unsolvable_iff d allowed).mp yes
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact repair_some d allowed hr

include allowed in
/-- Theorem 21.34(2). No returned answer is equivalent to the absence
of a single valid output for the whole fiber. -/
theorem choose_none_iff :
    choose d ks xs = none ↔ ¬ ∃ z, ∀ x ∈ xs, valid law s x z := by
  change choose d ks xs = none ↔ ¬ ∃ z, ∀ x ∈ ({x | x ∈ xs} : Set U), valid law s x z
  rw [choose, common_iff]
  split
  · rename_i yes
    have h := (all_unsolvable_iff d allowed).mp yes
    exact ⟨fun e => (nomatch e), fun f => (f (.inl h)).elim⟩
  · rename_i no
    rw [Option.map_eq_none_iff, repair_none_iff d allowed]
    have h := mt (all_unsolvable_iff d allowed).mpr no
    exact ⟨fun f => Or.rec h f, fun f hx => f (.inr hx)⟩

end SHIGURE.Overwrite.Choice
