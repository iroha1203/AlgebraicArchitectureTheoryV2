import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Monotone

/-! # Surviving failures as certificates

Theorem 20.25 and Proposition 20.26.

## Implementation notes

The finite table and the affine procedure return the same kind of
certificate. It contains an original failure and the fact that every
selected reading leaves the failure intact. When all candidates were
tested it is a certificate for every possible selection at once.
-/

namespace SHIGURE.LocalVisibility.Supplement.Menu

universe i d x w j z
variable {I : Type i} {E : Type d} {X : I → Type x} {W : E → Type w} {J : Type j}
variable {S : Shared X W} (M : Menu S J) {Z : I → Type z}
variable (e : ∀ i, X i → Z i) (ok : ∀ i, Set (Z i))

/-- An initial failure left unresolved by all selected readings. -/
abbrev Residual (s : Finset J) :=
  {b : M.Failure e ok // ¬ ∃ j ∈ s, M.Separates b j}

/-- An actual initial failure surviving all permitted additions. -/
abbrev Obstruction :=
  {b : M.Failure e ok // ∀ j, ¬ M.Separates b j}

/-- A remaining failure proves insufficiency of this selection. -/
theorem residual_invalid {s : Finset J} (b : M.Residual e ok s) :
    ¬ M.Sufficient e ok s :=
  fun h => b.property ((M.sufficient_iff_separates e ok s).mp h b.val)

/-- An unresolved failure after scanning the full list refutes every completion. -/
def obstructionOfFull {s : Finset J} (full : ∀ j, j ∈ s) (b : M.Residual e ok s) :
    M.Obstruction e ok :=
  ⟨b.val, fun j hj => b.property ⟨j, full j, hj⟩⟩

/-- The same returned failure applies to each smaller public product. -/
def remaining (b : M.Obstruction e ok) (s : Finset J) : M.Residual e ok s :=
  ⟨b.val, fun ⟨j, _, hj⟩ => b.property j hj⟩

/-- The unresolvable failure proves that no selected set will suffice. -/
theorem obstruction_invalid (b : M.Obstruction e ok) : ¬ ∃ s, M.Sufficient e ok s :=
  M.no_completion e ok b.val b.property

/-- Theorem 20.25. The returned witness has empty separation set. -/
theorem obstruction_empty [Fintype J] [Fintype E]
    [∀ j i, DecidableEq ((M.extra j).localValue i)]
    [∀ j d, DecidableEq ((M.extra j).sharedValue d)]
    (b : M.Obstruction e ok) : M.separators b.val = ∅ :=
  (M.separators_empty_iff b.val).mpr b.property

/-- Forgetting a computed counterexample gives the Boolean decision
interface used in the two optimization procedures. -/
def decisionOfCheck (s : Finset J)
    (check : M.Sufficient e ok s ⊕' M.Residual e ok s) : Decidable (M.Sufficient e ok s) :=
  match check with
  | .inl h => isTrue h
  | .inr b => isFalse (M.residual_invalid e ok b)

end SHIGURE.LocalVisibility.Supplement.Menu
