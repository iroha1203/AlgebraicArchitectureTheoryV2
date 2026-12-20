import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Menu

/-! # The two kinds of initial failure

Theorem 20.25 and the counterexamples returned in Proposition 20.26.

## Implementation notes

The first kind uses a pair in the whole local candidate table. The
second uses all the coordinates of an actual local solution tuple.
Both types retain evidence that the initial publication fails. They
are independent of the selected subset, including in the affine case.
-/

namespace SHIGURE.LocalVisibility.Supplement.Menu

universe i d x w j z
variable {I : Type i} {E : Type d} {X : I → Type x} {W : E → Type w} {J : Type j}
variable {S : Shared X W} (M : Menu S J) {Z : I → Type z}
variable (e : ∀ i, X i → Z i) (ok : ∀ i, Set (Z i))

/-- Test for an initial visibility failure at the given patch. -/
def pairFails (i : I) (p : X i × X i) : Prop :=
  M.initial.r i p.1 = M.initial.r i p.2 ∧ e i p.1 ≠ e i p.2

/-- Test for an initially false public match of local solutions. -/
def familyFails (x : ∀ i, lawful e ok i) : Prop :=
  x ∈ S.published (lawful e ok) M.initial.u ∧ x ∉ S.actual (lawful e ok)

/-- An initial counterexample to factorization, before any selection. -/
abbrev BadPair := Σ i, {p : X i × X i // M.pairFails e i p}

/-- An initial false match, before any selection. -/
abbrev BadFamily := {x : ∀ i, lawful e ok i // M.familyFails e ok x}

/-- The failure index of (20.9) has one of these two forms. -/
abbrev Failure := M.BadPair e ⊕ M.BadFamily e ok

variable {e ok}

/-- An added reading separates a local pair when the two new local
values differ. It separates a tuple when a new overlap equality fails. -/
def Separates : M.Failure e ok → J → Prop
  | .inl p, j =>
    (M.extra j).r p.1 p.2.val.1 ≠ (M.extra j).r p.1 p.2.val.2
  | .inr x, j =>
    ∃ d, (M.extra j).u d (S.first d (x.val (S.left d)).val) ≠
      (M.extra j).u d (S.second d (x.val (S.right d)).val)

/-- A local pair remains indistinguishable precisely when no selected
publication separates it. -/
theorem pair_remains_iff (s : Finset J) (p : M.BadPair e) :
    M.r s p.1 p.2.val.1 = M.r s p.1 p.2.val.2 ↔
      ¬ ∃ j ∈ s, M.Separates (ok := ok) (.inl p) j := by
  rw [r_eq_iff, and_iff_right p.2.property.1]
  simp only [Separates, not_exists, not_and, not_not]

/-- A false match is removed exactly by an additional shared distinction
at some overlap. Its original failure of actual matching persists. -/
theorem family_remains_iff (s : Finset J) (x : M.BadFamily e ok) :
    x.val ∈ S.published (lawful e ok) (M.u s) ↔
      ¬ ∃ j ∈ s, M.Separates (.inr x) j := by
  constructor
  · rintro h ⟨j, hj, d, hd⟩
    exact hd (((M.u_eq_iff s d _ _).mp (h d)).2 j hj)
  · intro h d
    apply (M.u_eq_iff s d _ _).mpr
    refine ⟨x.property.1 d, fun j hj => ?_⟩
    exact Classical.byContradiction fun hn => h ⟨j, hj, d, hn⟩

end SHIGURE.LocalVisibility.Supplement.Menu
