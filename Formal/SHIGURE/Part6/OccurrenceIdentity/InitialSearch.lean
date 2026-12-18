import Formal.SHIGURE.Part6.OccurrenceIdentity.SoundReports
import Formal.SHIGURE.Part6.OccurrenceIdentity.ProductReadings

/-! # Finite search with an initial reading (Theorem 17.11)

## Implementation notes

The finite enumerations and evaluation decisions are those of Proposition 17.8.
Only the values of the initial reading on actual occurrences are compared, so
the codomain needs decidable equality but no enumeration. The filter and the
report share the same search for a pair violating (17.6). A Boolean inclusion
test alone would lose this witness. The report extends the existing inspection
of Definition 17.4, retaining the earlier reason when soundness already fails.
-/

namespace SHIGURE.Occurrence.Enumeration

universe u

variable {σ : Signature.{u}} {E : σ.SortType → Type u} {P : System (σ := σ) E}
  {V : Vocabulary (σ := σ) E} (I : Enumeration P)
  {W : σ.SortType → Type u} (p : ∀ s, E s → W s) [∀ s, DecidableEq (W s)]

/-- The extra check in Theorem 17.11 searches within each sort for a pair
merged by the candidate but distinguished by the given reading. -/
def initialMismatch (c : Candidate (σ := σ) E) : Option (Pair (σ := σ) E) :=
  letI := c.decideRel
  I.sorts.findSome? fun s =>
    (I.values s).findSome? fun x => (I.values s).findSome? fun y =>
      if (c.family s).r x y ∧ p s x ≠ p s y then some ⟨s, x, y⟩ else none

/-- Exhausting the enumerated pairs establishes the kernel bound of (17.6). -/
theorem initialMismatch_none_iff (c : Candidate (σ := σ) E) :
    I.initialMismatch p c = none ↔ c.family ≤ fun s => Setoid.ker (p s) := by
  simp only [initialMismatch, List.findSome?_eq_none_iff, I.mem_sorts, I.mem_values,
    true_implies, ite_eq_right_iff, reduceCtorEq, imp_false, not_and, ne_eq, not_not]
  exact ⟨fun h s x y => h s x y, fun h s x y hxy => h s hxy⟩

/-- Every witness returned by the initial check violates the required inclusion. -/
theorem initialMismatch_some (c : Candidate (σ := σ) E) {a}
    (h : I.initialMismatch p c = some a) :
    (c.family a.1).r a.2.1 a.2.2 ∧ p a.1 a.2.1 ≠ p a.1 a.2.2 := by
  unfold initialMismatch at h
  obtain ⟨s, _, hs⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨x, _, hx⟩ := List.exists_of_findSome?_eq_some hs
  obtain ⟨y, _, hy⟩ := List.exists_of_findSome?_eq_some hx
  split at hy
  · cases hy
    assumption
  · contradiction

variable [DecidableEq σ.SortType] [∀ s, DecidableEq (E s)]
  (d : ∀ c : Candidate (σ := σ) E, Decidable (∀ t : Test V, Test.Passes c.family t))

/-- Theorem 17.11, retain whole families from Proposition 17.8 for simultaneous
optimization, using the initial reading in every sort. -/
def eligible : List (Candidate (σ := σ) E) :=
  (I.soundList d).filter fun c => (I.initialMismatch p c).isNone

/-- Soundness supplies the closure and context bounds of (17.6), leaving
precisely the initial kernel bound for the second filter. -/
theorem mem_eligible (c : Candidate (σ := σ) E) :
    c ∈ I.eligible p d ↔ V.Sound P c.family ∧ c.family ≤ fun s => Setoid.ker (p s) := by
  rw [eligible, List.mem_filter, I.mem_soundList, Option.isNone_iff_eq_none,
    I.initialMismatch_none_iff]

/-- Completeness of the search in Theorem 17.11 for arbitrary families,
without requiring the given family to carry decisions. -/
theorem eligible_iff (θ : ∀ s, Setoid (E s)) :
    (V.Sound P θ ∧ θ ≤ fun s => Setoid.ker (p s)) ↔
      ∃ c ∈ I.eligible p d, c.family = θ := by
  constructor
  · rintro ⟨hs, hp⟩
    obtain ⟨c, _, rfl⟩ := (I.sound_iff_mem d θ).mp hs
    exact ⟨c, (I.mem_eligible p d c).mpr ⟨hs, hp⟩, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (I.mem_eligible p d c).mp hc

/-- The empty result decides absence of a compatible sound identification. -/
theorem eligible_empty_iff :
    (I.eligible p d).isEmpty = true ↔
      ¬ ∃ θ, V.Sound P θ ∧ θ ≤ fun s => Setoid.ker (p s) := by
  rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro h ⟨θ, hθ⟩
    obtain ⟨c, hc, _⟩ := (I.eligible_iff p d θ).mp hθ
    exact h c hc
  · exact fun h c hc => h ⟨c.family, (I.mem_eligible p d c).mp hc⟩

variable (B : Inspection V)

/-- Extend the report of Proposition 17.8 with the failing pair of Theorem 17.11
for each sound candidate removed by the initial reading. -/
def initialReport :=
  (I.report B).map fun (c, r) =>
    (c, r.map Sum.inl <|> (I.initialMismatch p c).map Sum.inr)

/-- Each candidate occurs with the result of its two successive checks. -/
theorem mem_initialReport (c : Candidate (σ := σ) E) (r) :
    (c, r) ∈ I.initialReport p B ↔
      ((I.failure B c).map Sum.inl <|> (I.initialMismatch p c).map Sum.inr) = r := by
  simp only [initialReport, List.mem_map, Prod.exists, I.mem_report, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, rfl, rfl, h⟩
    exact h
  · exact fun h => ⟨c, I.failure B c, rfl, rfl, h⟩

/-- A successful entry agrees with the search using the same inspection. -/
theorem initialReport_none_iff (c : Candidate (σ := σ) E) :
    (c, none) ∈ I.initialReport p B ↔ c ∈ I.eligible p B.decideTests := by
  rw [I.mem_initialReport, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff,
    Option.map_eq_none_iff, Option.map_eq_none_iff, I.failure_none_iff, I.initialMismatch_none_iff,
    I.mem_eligible]

/-- A rejection retains the earlier inspection result (decoded by `failure_some`)
or exhibits the precise mismatch in a sound candidate. -/
theorem initialReport_some (c : Candidate (σ := σ) E) {r}
    (h : (c, some r) ∈ I.initialReport p B) :
    match r with
    | .inl f => (c, some f) ∈ I.report B
    | .inr a => V.Sound P c.family ∧ (c.family a.1).r a.2.1 a.2.2 ∧
        p a.1 a.2.1 ≠ p a.1 a.2.2 := by
  rw [I.mem_initialReport, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_some_iff, Option.map_eq_some_iff, Option.map_eq_none_iff,
    Option.map_eq_some_iff] at h
  rcases h with ⟨f, hf, rfl⟩ | ⟨hs, a, ha, rfl⟩
  · exact (I.mem_report B c _).mpr hf
  · exact ⟨(I.failure_none_iff B c).mp hs, I.initialMismatch_some p c ha⟩

/-- Theorem 17.11, a complete list of rejections is equivalent to
nonexistence of a sound family respecting the given reading. -/
theorem no_eligible_iff :
    (¬ ∃ θ, V.Sound P θ ∧ θ ≤ fun s => Setoid.ker (p s)) ↔
      ∀ c, ∃ r, (c, some r) ∈ I.initialReport p B := by
  rw [← I.eligible_empty_iff p B.decideTests, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  simp only [← I.initialReport_none_iff p B, I.mem_initialReport]
  exact forall_congr' fun c => Option.ne_none_iff_exists'

/-- Theorem 17.11, the same report certifies absence of any sound product.
For existence alone the quotient classes supply attributes, even on empty sorts. -/
theorem no_soundProduct_iff :
    (¬ ∃ (U : σ.SortType → Type u) (a : ∀ s, E s → U s), V.SoundProduct P p a) ↔
      ∀ c, ∃ r, (c, some r) ∈ I.initialReport p B := by
  rw [← I.no_eligible_iff p B]
  apply not_congr
  constructor
  · rintro ⟨U, a, h⟩
    exact ⟨products p a, h, fun s _ _ hxy => (h.bounds.2 s hxy).1⟩
  · rintro ⟨θ, hs, hp⟩
    let a := fun s => Quotient.mk (θ s)
    have he : products p a = θ := by
      funext s
      refine Setoid.ext fun x y => ?_
      rw [products, joint_iff]
      exact ⟨fun h => Quotient.exact h.2, fun h => ⟨hp s h, Quotient.sound h⟩⟩
    exact ⟨fun s => Quotient (θ s), a, show V.Sound P (products p a) from he.symm ▸ hs⟩

end SHIGURE.Occurrence.Enumeration
