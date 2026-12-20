import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Weighted

/-! # Finite candidates and exact weighted queries

Setting 21.19. We fix a required output, a family of typed readouts and
a finite set of current candidates.

## Implementation notes

The subset carries the finite data at a node. Restricting the input type
to that subset reuses the history rules of §§20.4 and 21.4, so even a
procedure asking repeated or useless questions competes in the infimum.
Only the computation of images and fibers needs decidable equality of
replies. The query alphabet and the output type need not be finite.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNReal ENNReal

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}

/-- Setting 21.19. Limit the possible inputs to the candidates at this node. -/
def restricted (q : ∀ j : J, U → A j) (s : Finset U) (j : J) (x : s) : A j :=
  q j x.val

/-- Setting 21.19. Equality with the required output on each candidate. -/
def goal (p : U → Z) (s : Finset U) (x : s) (z : Z) : Prop :=
  p x.val = z

/-- The value `V(A)` in Theorem 21.20, defined by optimization over
all correct pointwise terminating history rules. -/
noncomputable def value (q : ∀ j : J, U → A j) (p : U → Z)
    (c : J → ℝ≥0) (s : Finset U) : ℝ≥0∞ :=
  adaptiveCost (restricted q s) (goal p s) c

/-- The static optimum of Setting 21.19, using Theorem 20.4 on the
realizable readings of an input in the current candidate set. -/
noncomputable def staticValue (q : ∀ j : J, U → A j) (p : U → Z)
    (c : J → ℝ≥0) (s : Finset U) : ℝ≥0∞ :=
  staticCost (restricted q s) (goal p s) c

/-- Theorem 21.20. Pairwise constancy includes the empty candidate set
without requiring any default output. -/
def Uniform (p : U → Z) (s : Finset U) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, p x = p y

/-- API identifying the stopping test with a subsingleton output image. -/
theorem uniform_iff (p : U → Z) (s : Finset U) :
    Uniform p s ↔ (p '' (s : Set U)).Subsingleton := by
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact h x hx y hy
  · exact fun h x hx y hy => h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- API for evaluating the stopping test on finite tables. -/
instance decidableUniform [DecidableEq Z] (p : U → Z) (s : Finset U) :
    Decidable (Uniform p s) :=
  inferInstanceAs (Decidable (∀ x ∈ s, ∀ y ∈ s, p x = p y))

/-- The separating edge `E_{u,v}` of Theorem 21.20. -/
def separators (q : ∀ j : J, U → A j) (x y : U) : Set J :=
  {j | q j x ≠ q j y}

/-- API for testing a single separating index. -/
theorem mem_separators {q : ∀ j : J, U → A j} {x y : U} {j : J} :
    j ∈ separators q x y ↔ q j x ≠ q j y := Iff.rfl

/-- Theorem 21.20. The static set meets every separating edge on which
the two required outputs disagree. -/
def Hits (q : ∀ j : J, U → A j) (p : U → Z) (s : Finset U) (t : Set J) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, p x ≠ p y → (t ∩ separators q x y).Nonempty

/-- Theorem 21.20. A terminal state has value zero even for an empty output type. -/
theorem value_uniform (q : ∀ j : J, U → A j) (c : J → ℝ≥0)
    {p : U → Z} {s : Finset U} (h : Uniform p s) : value q p c s = 0 := by
  cases isEmpty_or_nonempty s with
  | inl he =>
    haveI := he
    exact adaptiveCost_of_isEmpty _ _ _
  | inr hn =>
    obtain ⟨x⟩ := hn
    exact adaptiveCost_zero (restricted q s) c (p x.val)
      (valid := goal p s) (fun y => h y.val y.property x.val x.property)

/-- Setting 21.19. Restricting to the empty input type costs zero,
even when no values exist from which to choose a leaf label. -/
theorem value_empty (q : ∀ j : J, U → A j) (p : U → Z) (c : J → ℝ≥0) :
    value q p c ∅ = 0 :=
  value_uniform q c (fun _ hx => (Finset.notMem_empty _ hx).elim)

section Replies

variable [∀ j, DecidableEq (A j)]

/-- Theorem 21.20. The finite set of possible replies to a question. -/
def replies (q : ∀ j : J, U → A j) (s : Finset U) (j : J) : Finset (A j) :=
  s.image (q j)

/-- Theorem 21.20. Retain exactly the candidates giving the specified reply. -/
def fiber (q : ∀ j : J, U → A j) (s : Finset U) (j : J) (a : A j) : Finset U :=
  s.filter (fun x => q j x = a)

/-- API exposing a candidate producing a realized reply. -/
theorem mem_replies {q : ∀ j : J, U → A j} {s : Finset U} {j : J} {a : A j} :
    a ∈ replies q s j ↔ ∃ x ∈ s, q j x = a :=
  Finset.mem_image

/-- API for transferring inputs into and out of a reply branch. -/
theorem mem_fiber {q : ∀ j : J, U → A j} {s : Finset U} {j : J} {a : A j} {x : U} :
    x ∈ fiber q s j a ↔ x ∈ s ∧ q j x = a :=
  Finset.mem_filter

end Replies

end SHIGURE.Query.DecisionTree
