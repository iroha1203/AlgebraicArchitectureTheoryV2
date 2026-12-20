import Formal.SHIGURE.Part6.LocalVisibilityGluing.Visibility

/-! # Public and actual matching of local solutions

Construction 20.21 and the injectivity criterion of Theorem 20.22.

## Implementation notes

An edge names a pair of patches and their two restrictions to one value
type. The coordinate construction uses exactly the pairs `i < j`. Keeping
the edge index separate also allows a table of restrictions and a linear
presentation to use this same comparison. Families consist of the original
local solutions, so equality of observations never identifies two solutions.
-/

namespace SHIGURE.LocalVisibility

universe i e x w o p a b
variable {I : Type i} {E : Type e}

/-- Construction 20.21. Two independently selected candidates supply
values in the same shared space at each overlap. -/
@[ext]
structure Shared (X : I → Type x) (W : E → Type w) where
  /-- Index of the first patch. -/
  left : E → I
  /-- Index of the second patch. -/
  right : E → I
  /-- Restriction from the first patch. -/
  first : ∀ d, X (left d) → W d
  /-- Restriction from the second patch. -/
  second : ∀ d, X (right d) → W d

namespace Shared

variable {X : I → Type x} {W : E → Type w} {O : I → Type o} {P : E → Type p}
variable (S : Shared X W)

/-- Construction 20.21. Both sides can obtain the same shared reading
from their respective local public information. -/
def Available (r : ∀ i, X i → O i) (u : ∀ d, W d → P d) : Prop :=
  ∀ d, ∃ (l : O (S.left d) → P d) (t : O (S.right d) → P d),
    u d ∘ S.first d = l ∘ r (S.left d) ∧ u d ∘ S.second d = t ∘ r (S.right d)

/-- Each shared reading in Construction 20.21 is visible on both patches,
even when the corresponding candidate set is empty. -/
theorem Available.visible {S : Shared X W} {r : ∀ i, X i → O i} {u : ∀ d, W d → P d}
    (h : S.Available r u) (d : E) :
    Visible (r (S.left d)) (u d ∘ S.first d) ∧
      Visible (r (S.right d)) (u d ∘ S.second d) := by
  obtain ⟨l, t, hl, ht⟩ := h d
  exact ⟨⟨l ∘ Subtype.val, hl⟩, ⟨t ∘ Subtype.val, ht⟩⟩

/-- Setting 20.24. Appending local and shared observations preserves the
two decoding equations when the new observations supply their own decoders. -/
theorem Available.append {S : Shared X W} {r : ∀ i, X i → O i} {u : ∀ d, W d → P d}
    {O' : I → Type a} {P' : E → Type b} {r' : ∀ i, X i → O' i}
    {u' : ∀ d, W d → P' d} (h : S.Available r u) (h' : S.Available r' u') :
    S.Available (fun i x => (r i x, r' i x)) (fun d y => (u d y, u' d y)) := by
  intro d
  obtain ⟨l, t, hl, ht⟩ := h d
  obtain ⟨l', t', hl', ht'⟩ := h' d
  exact ⟨Prod.map l l', Prod.map t t',
    funext fun x => Prod.ext (congrFun hl x) (congrFun hl' x),
    funext fun x => Prod.ext (congrFun ht x) (congrFun ht' x)⟩

variable (F : ∀ i, Set (X i)) (u : ∀ d, W d → P d)

/-- The actual matching set in (20.7). -/
def actual : Set (∀ i, F i) :=
  {x | ∀ d, S.first d (x (S.left d)).val = S.second d (x (S.right d)).val}

/-- The public matching set in (20.7). -/
def published : Set (∀ i, F i) :=
  {x | ∀ d, u d (S.first d (x (S.left d)).val) = u d (S.second d (x (S.right d)).val)}

/-- Membership API for the full shared values in (20.7). -/
theorem mem_actual (x : ∀ i, F i) :
    x ∈ S.actual F ↔ ∀ d, S.first d (x (S.left d)).val = S.second d (x (S.right d)).val :=
  Iff.rfl

/-- Membership API for the compressed shared values in (20.7). -/
theorem mem_published (x : ∀ i, F i) :
    x ∈ S.published F u ↔
      ∀ d, u d (S.first d (x (S.left d)).val) = u d (S.second d (x (S.right d)).val) :=
  Iff.rfl

/-- The public test of (20.7) can be made on the local readings themselves
using the given extraction maps on both sides. -/
theorem published_iff_readings (r : ∀ i, X i → O i)
    (l : ∀ d, O (S.left d) → P d) (t : ∀ d, O (S.right d) → P d)
    (hl : ∀ d, u d ∘ S.first d = l d ∘ r (S.left d))
    (ht : ∀ d, u d ∘ S.second d = t d ∘ r (S.right d)) (x : ∀ i, F i) :
    x ∈ S.published F u ↔
      ∀ d, l d (r (S.left d) (x (S.left d)).val) = t d (r (S.right d) (x (S.right d)).val) := by
  apply forall_congr'
  intro d
  exact Iff.of_eq (congrArg₂ Eq (congrFun (hl d) (x (S.left d)).val)
    (congrFun (ht d) (x (S.right d)).val))

/-- Any actual match survives every compression in Construction 20.21. -/
theorem actual_subset_published : S.actual F ⊆ S.published F u :=
  fun _ hx d => congrArg (u d) (hx d)

/-- Faithfulness of public matching in Construction 20.21. -/
def Faithful : Prop := S.published F u = S.actual F

/-- Theorem 20.22. It suffices and is necessary to rule out public
matches of solutions which disagree in an actual shared value. -/
theorem faithful_iff : S.Faithful F u ↔ ∀ x ∈ S.published F u, x ∈ S.actual F :=
  ⟨fun h _ hx => (show S.published F u = S.actual F from h) ▸ hx,
    fun h => Set.Subset.antisymm (fun x => h x) (S.actual_subset_published F u)⟩

/-- Values appearing on either side of one overlap in a family of local
solutions. This set is empty when there is no such family. -/
def seen (d : E) : Set (W d) :=
  Set.range (fun x : ∀ i, F i => S.first d (x (S.left d)).val) ∪
    Set.range (fun x : ∀ i, F i => S.second d (x (S.right d)).val)

/-- Theorem 20.22. Injectivity is needed here only on attained values. -/
theorem faithful_of_injOn (h : ∀ d, Set.InjOn (u d) (S.seen F d)) :
    S.Faithful F u := by
  apply (S.faithful_iff F u).mpr
  intro x hx d
  exact h d (Or.inl ⟨x, rfl⟩) (Or.inr ⟨x, rfl⟩) (hx d)

/-- Theorem 20.22 for injective public readings on the entire value types. -/
theorem faithful_of_injective (h : ∀ d, Function.Injective (u d)) :
    S.Faithful F u :=
  S.faithful_of_injOn F u fun d _ _ _ _ he => h d he

/-- Reading more shared information preserves faithfulness in §20.11. -/
theorem Faithful.refine {S : Shared X W} {F : ∀ i, Set (X i)} {u : ∀ d, W d → P d}
    {P' : E → Type b} {u' : ∀ d, W d → P' d} (h : S.Faithful F u)
    (h' : ∀ d, ∀ ⦃x y⦄, u' d x = u' d y → u d x = u d y) :
    S.Faithful F u' :=
  (S.faithful_iff F u').mpr fun x hx =>
    (S.faithful_iff F u).mp h x fun d => h' d (hx d)

end Shared
end SHIGURE.LocalVisibility
