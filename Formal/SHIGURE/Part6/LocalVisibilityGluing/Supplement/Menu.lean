import Formal.SHIGURE.Part6.LocalVisibilityGluing.LocalCandidates
import Mathlib.Data.Finset.Basic

/-! # Initial and selectable public readings

Setting 20.24 and the two simultaneous requirements of Theorem 20.25.

## Implementation notes

A publication can have a distinct codomain at each patch and edge.
The selected value is the actual product with the initial value. In
particular a single index can supply both endpoint copies of a shared
reading, with its cost counted just once. The candidate family, Law and
accepted values are kept separate from every choice of publications.
-/

namespace SHIGURE.LocalVisibility.Supplement

universe i d x w o p j z
variable {I : Type i} {E : Type d} {X : I → Type x} {W : E → Type w}

/-- A collection of local and shared readings for fixed restriction maps. -/
structure Publication (S : Shared X W) where
  /-- Public codomain at each patch. -/
  localValue : I → Type o
  /-- Public codomain at each overlap. -/
  sharedValue : E → Type p
  /-- The value published by a local candidate. -/
  r : ∀ i, X i → localValue i
  /-- The common test applied at both endpoints. -/
  u : ∀ d, W d → sharedValue d

/-- Setting 20.24. The index type is the finite candidate set in the
algorithms. Definitions also apply to finite selections in larger menus. -/
structure Menu (S : Shared X W) (J : Type j) where
  /-- The fixed readings of Construction 20.21. -/
  initial : Publication S
  /-- The new reading indexed by one candidate. -/
  extra : J → Publication S

namespace Menu

variable {J : Type j} {S : Shared X W} (M : Menu S J)

/-- The endpoint extraction requirement, separately for each added publication. -/
def Available : Prop :=
  S.Available M.initial.r M.initial.u ∧ ∀ j, S.Available (M.extra j).r (M.extra j).u

/-- The local publication after selecting the indices in `s`. -/
def r (s : Finset J) (i : I) (x : X i) :
    M.initial.localValue i × (∀ j : s, (M.extra j.val).localValue i) :=
  (M.initial.r i x, fun j => (M.extra j.val).r i x)

/-- The shared publication after making the same selection. -/
def u (s : Finset J) (d : E) (x : W d) :
    M.initial.sharedValue d × (∀ j : s, (M.extra j.val).sharedValue d) :=
  (M.initial.u d x, fun j => (M.extra j.val).u d x)

/-- The selected local observations agree exactly when the initial
reading and each selected addition agree. -/
theorem r_eq_iff (s : Finset J) (i : I) (x y : X i) :
    M.r s i x = M.r s i y ↔
      M.initial.r i x = M.initial.r i y ∧ ∀ j ∈ s, (M.extra j).r i x = (M.extra j).r i y := by
  rw [r, r, Prod.mk.injEq, funext_iff, Subtype.forall]

/-- The analogous equality on each shared space. -/
theorem u_eq_iff (s : Finset J) (d : E) (x y : W d) :
    M.u s d x = M.u s d y ↔
      M.initial.u d x = M.initial.u d y ∧ ∀ j ∈ s, (M.extra j).u d x = (M.extra j).u d y := by
  rw [u, u, Prod.mk.injEq, funext_iff, Subtype.forall]

variable {Z : I → Type z} (e : ∀ i, X i → Z i) (ok : ∀ i, Set (Z i))

/-- Setting 20.24. Local visibility on all candidates and faithful
matching of the actual local solutions are both required. -/
def Sufficient (s : Finset J) : Prop :=
  (∀ i, Visible (M.r s i) (e i)) ∧ S.Faithful (lawful e ok) (M.u s)

/-- An empty selection tests just the two original requirements. -/
theorem sufficient_empty_iff :
    M.Sufficient e ok ∅ ↔
      (∀ i, Visible (M.initial.r i) (e i)) ∧ S.Faithful (lawful e ok) M.initial.u := by
  simp only [Sufficient, visible_iff, Query.Sufficient, Function.FactorsThrough,
    Shared.faithful_iff, Shared.mem_published, r_eq_iff, u_eq_iff, Finset.notMem_empty,
    false_implies, implies_true, and_true]

end Menu
end SHIGURE.LocalVisibility.Supplement
