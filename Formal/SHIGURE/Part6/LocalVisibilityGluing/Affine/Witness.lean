import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Data

/-! # Counterexamples for affine public completion

The two forms of failure in Theorem 20.25 and Proposition 20.26.

## Implementation notes

The counterexamples contain candidates and solution families in the
original spaces. Their correctness proofs are erased during execution.
Using subtypes allows the same counterexample to be passed on to the
finite optimization without repeating the matrix calculation.
-/

namespace SHIGURE.LocalVisibility.Affine.Data

open Matrix Smith
universe r i d
variable {R : Type r} [CommRing R] {I : Type i} {E : Type d} (D : Data R I E)
variable {b : I → ℕ} {q : E → ℕ}
variable (B : ∀ i, Mat R (b i) (D.n i)) (Q : ∀ d, Mat R (q d) (D.w d))

/-- The first form of failure consists of two admissible states on one
patch, with equal public readings and different complete evaluations. -/
abbrev BadPair :=
  Σ i, {p : D.X i × D.X i // D.r B i p.1 = D.r B i p.2 ∧ D.e i p.1 ≠ D.e i p.2}

/-- The second form of failure retains all internal coordinates of a
family passing only the public comparison. -/
abbrev BadFamily :=
  {x : ∀ i, D.F i // x ∈ D.shared.published D.F (D.u Q) ∧ x ∉ D.shared.actual D.F}

/-- Either kind of counterexample requested in Proposition 20.26. -/
abbrev Failure := D.BadPair B ⊕ D.BadFamily Q

/-- Every pair rules out simultaneous visibility. -/
theorem badPair_not_visible (p : D.BadPair B) :
    ¬ ∀ i, Visible (D.r B i) (D.e i) :=
  fun h => not_visible_of_pair p.2.property.1 p.2.property.2 (h p.1)

/-- Every false match rules out faithfulness on the actual solution sets. -/
theorem badFamily_not_faithful (x : D.BadFamily Q) :
    ¬ D.shared.Faithful D.F (D.u Q) :=
  fun h => x.property.2 ((D.shared.faithful_iff _ _).mp h x.val x.property.1)

/-- The two output branches of Proposition 20.26 are disjoint. -/
theorem failure_not_sufficient (x : D.Failure B Q) :
    ¬ ((∀ i, Visible (D.r B i) (D.e i)) ∧ D.shared.Faithful D.F (D.u Q)) := by
  rintro ⟨hv, hf⟩
  cases x with
  | inl p => exact D.badPair_not_visible B p hv
  | inr y => exact D.badFamily_not_faithful Q y hf

end SHIGURE.LocalVisibility.Affine.Data
