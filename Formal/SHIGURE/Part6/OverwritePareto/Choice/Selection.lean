import Formal.SHIGURE.Part6.OverwritePareto.Choice.Validity

/-! # Choosing one concrete replacement for a list of inputs

## Implementation notes

The second class of Theorem 21.34 fixes the actual edge set and uses
one simultaneous equation system for all the candidates of a fiber.
The solver is a function. Its specification is a separate predicate,
so a failed test can also be stated on an incorrect implementation.
Both the field and integer implementations stack the input equations.
A separate test on singleton systems checks the failure answer, since
failure of a simultaneous system alone cannot justify it.
-/

namespace SHIGURE.Overwrite.Choice

universe u e v
variable {U : Type u} {E : Type e} {V : E → Type v}

/-- Theorem 21.34(2). For the selected edges compute one assignment
for a list of input rows. The list may be empty. -/
abbrev SystemSolver (U : Type u) (V : E → Type v) := ∀ k, List U → Option (V k)

/-- Theorem 21.34(2). Exactness of a simultaneous solver with respect
to a given law on the original inputs. -/
structure SolvesSystems (law : ∀ k, U → V k → Prop) (d : SystemSolver U V) : Prop where
  /-- Failure excludes every common vector and detects every empty solution set. -/
  none_iff : ∀ k xs, d k xs = none ↔ ¬ ∃ a, ∀ x ∈ xs, law k x a
  /-- A returned vector satisfies the law on all listed rows. -/
  sound : ∀ k xs a, d k xs = some a → ∀ x ∈ xs, law k x a

variable {law : ∀ k, U → V k → Prop} (d : SystemSolver U V)

/-- Theorem 21.34(2). Search through the actual permitted edge sets
and return the first with a common solution, together with that solution. -/
def repair (ks : List E) (xs : List U) : Option (Sigma V) :=
  ks.findSome? (fun k => (d k xs).map (Sigma.mk k))

/-- Theorem 21.34(2). Test impossibility at every input separately.
Otherwise try to construct a common repair. The outer failure means no
shared output exists, while `some none` is an actual shared answer. -/
def choose (ks : List E) (xs : List U) : Option (Output V) :=
  if xs.all (fun x => (repair d ks [x]).isNone) then some none
  else (repair d ks xs).map some

variable [Preorder E] {s : E} {ks : List E} {xs : List U}
variable {d} (ok : SolvesSystems law d) (allowed : ∀ k, k ∈ ks ↔ k ≤ s)

include ok allowed in
/-- API for the absence of a common concrete repair. -/
theorem repair_none_iff :
    repair d ks xs = none ↔ ¬ ∃ k, k ≤ s ∧ ∃ a, ∀ x ∈ xs, law k x a := by
  simp only [repair, List.findSome?_eq_none_iff, Option.map_eq_none_iff,
    allowed, ok.none_iff]
  exact ⟨fun h ⟨k, hk, ha⟩ => h k hk ha, fun h k hk ha => h ⟨k, hk, ha⟩⟩

include ok allowed in
/-- Theorem 21.34(2). The very same pair is valid on each input row. -/
theorem repair_some {r : Sigma V} (h : repair d ks xs = some r) :
    ∀ x ∈ xs, valid law s x (some r) := by
  obtain ⟨k, hk, he⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp he
  exact fun x hx => valid_some.mpr ⟨(allowed k).mp hk, ok.sound k xs a ha x hx⟩

include ok allowed in
/-- A single-row test returns no repair precisely at an unsolvable input. -/
theorem repair_singleton (x : U) :
    repair d ks [x] = none ↔ x ∉ solv law s := by
  rw [repair_none_iff ok allowed, mem_solv]
  simp

include ok allowed in
/-- The test for the failure answer recognizes exactly the fibers on
which all rows are unsolvable. -/
theorem all_unsolvable_iff :
    xs.all (fun x => (repair d ks [x]).isNone) = true ↔
      ∀ x ∈ xs, x ∉ solv law s := by
  simp only [List.all_eq_true, Option.isNone_iff_eq_none, repair_singleton ok allowed]

include ok allowed in
/-- Theorem 21.34(2). The common answer, including a possible failure
answer, passes the original validity test on every row. -/
theorem choose_some {z : Output V} (h : choose d ks xs = some z) :
    ∀ x ∈ xs, valid law s x z := by
  rw [choose] at h
  split at h
  · rename_i yes
    cases h
    exact (all_unsolvable_iff ok allowed).mp yes
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact repair_some ok allowed hr

include ok allowed in
/-- Theorem 21.34(2). No returned answer is equivalent to the absence
of a single valid output for the whole fiber. -/
theorem choose_none_iff :
    choose d ks xs = none ↔ ¬ ∃ z, ∀ x ∈ xs, valid law s x z := by
  change choose d ks xs = none ↔ ¬ ∃ z, ∀ x ∈ ({x | x ∈ xs} : Set U), valid law s x z
  rw [choose, common_iff]
  split
  · rename_i yes
    have h := (all_unsolvable_iff ok allowed).mp yes
    exact ⟨fun e => (nomatch e), fun f => (f (.inl h)).elim⟩
  · rename_i no
    rw [Option.map_eq_none_iff, repair_none_iff ok allowed]
    have h := mt (all_unsolvable_iff ok allowed).mpr no
    exact ⟨fun f => Or.rec h f, fun f hx => f (.inr hx)⟩

end SHIGURE.Overwrite.Choice
