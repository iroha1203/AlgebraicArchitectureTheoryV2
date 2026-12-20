import Formal.SHIGURE.Part6.LocalVisibilityGluing.LocalCandidates
import Mathlib.Order.Basic

/-! # Unique gluing on a coordinate cover

Theorem 20.22, set-theoretic part.

## Implementation notes

The inverse reads a coordinate from any one patch containing it. We give
the construction as a function of a selector and show it is inverse to
restriction for every selector. Only the final passage from a cover stated
with an existential quantifier to a selector uses choice. No extension of
a local candidate to unused coordinates is needed.
-/

namespace SHIGURE.LocalVisibility.Rules

universe v d i a p
variable {V : Type v} {I : Type i} {D : V → Type d} {A : I → Type a}
variable (H : Rules D A) (patch : I → Set V) (inside : ∀ i a, H.support i a ⊆ patch i)
variable (F : ∀ i, Set (H.candidates patch inside i))

/-- The forward map in Theorem 20.22 retains each local solution, including
its internal coordinates. -/
def restrictions (x : H.solutions patch inside F) (i : I) : F i :=
  ⟨H.restrict patch inside x.val i, x.property i⟩

/-- Restricting to a patch and then reading a coordinate of a solution. -/
theorem restrictions_apply (x : H.solutions patch inside F) (i : I) (v : patch i) :
    (H.restrictions patch inside F x i).val.val v = x.val.val v := rfl

/-- The two restrictions of one global solution coincide on every overlap. -/
theorem restrictions_actual [LT I] (x : H.solutions patch inside F) :
    H.restrictions patch inside F x ∈ (H.shared patch inside).actual F :=
  fun _ => rfl

variable [LinearOrder I]

/-- Theorem 20.22. Equality on the ordered pairs of (20.7) makes the
coordinate independent of the patch, in either order. -/
theorem coordinate_eq (x : ∀ i, F i) (hx : x ∈ (H.shared patch inside).actual F)
    (i j : I) (v : V) (hi : v ∈ patch i) (hj : v ∈ patch j) :
    (x i).val.val ⟨v, hi⟩ = (x j).val.val ⟨v, hj⟩ := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact congrFun (hx ⟨(i, j), h⟩) ⟨v, hi, hj⟩
  · rfl
  · exact (congrFun (hx ⟨(j, i), h⟩) ⟨v, hj, hi⟩).symm

variable (pick : ∀ v, {i // v ∈ patch i})

/-- The inverse construction of Theorem 20.22 before checking the tests. -/
def glueCoordinates (x : ∀ i, F i) (v : V) : D v :=
  (x (pick v).val).val.val ⟨v, (pick v).property⟩

/-- The constructed assignment gives back all coordinates of each patch. -/
theorem restrict_glueCoordinates (x : ∀ i, F i)
    (hx : x ∈ (H.shared patch inside).actual F) (i : I) :
    (patch i).restrict (H.glueCoordinates patch inside F pick x) = (x i).val.val := by
  funext v
  exact H.coordinate_eq patch inside F x hx _ i v.val (pick v.val).property v.property

/-- Every primitive condition holds because the entire assigned patch is
recovered, including all coordinates in the support. -/
theorem glue_mem_omega (x : ∀ i, F i) (hx : x ∈ (H.shared patch inside).actual F) :
    H.glueCoordinates patch inside F pick x ∈ H.omega := by
  apply (H.omega_iff_restrict patch inside _).mpr
  intro i
  rw [H.restrict_glueCoordinates patch inside F pick x hx i]
  exact (x i).val.property

/-- After checking the primitive conditions, restriction of the resulting
candidate equals the entire original local candidate. -/
theorem restrict_glued_candidate (x : ∀ i, F i)
    (hx : x ∈ (H.shared patch inside).actual F) (i : I) :
    H.restrict patch inside ⟨_, H.glue_mem_omega patch inside F pick x hx⟩ i =
      (x i).val :=
  Subtype.ext (H.restrict_glueCoordinates patch inside F pick x hx i)

/-- The inverse in Theorem 20.22 lands in the global Law solution set. -/
def glue (x : (H.shared patch inside).actual F) : H.solutions patch inside F :=
  ⟨⟨_, H.glue_mem_omega patch inside F pick x.val x.property⟩, fun i =>
    (H.restrict_glued_candidate patch inside F pick x.val x.property i).symm ▸
      (x.val i).property⟩

/-- The glued solution restricts to the given family. -/
theorem restrictions_glue (x : (H.shared patch inside).actual F) :
    H.restrictions patch inside F (H.glue patch inside F pick x) = x.val :=
  funext fun i => Subtype.ext (H.restrict_glued_candidate patch inside F pick x.val x.property i)

/-- Any selection of covering patches recovers the initial global solution. -/
theorem glue_restrictions (x : H.solutions patch inside F) :
    H.glue patch inside F pick ⟨_, H.restrictions_actual patch inside F x⟩ = x :=
  Subtype.ext (Subtype.ext rfl)

/-- Theorem 20.22. Restriction and coordinate gluing are mutually inverse
on the solution set for any cover. -/
noncomputable def gluing (cover : ∀ v, ∃ i, v ∈ patch i) :
    H.solutions patch inside F ≃ (H.shared patch inside).actual F where
  toFun x := ⟨_, H.restrictions_actual patch inside F x⟩
  invFun := H.glue patch inside F fun v => ⟨_, (cover v).choose_spec⟩
  left_inv := H.glue_restrictions patch inside F _
  right_inv x := Subtype.ext (H.restrictions_glue patch inside F _ x)

/-- The forward map of the gluing equivalence is literally restriction. -/
theorem gluing_apply (cover : ∀ v, ∃ i, v ∈ patch i) (x : H.solutions patch inside F) :
    (H.gluing patch inside F cover x).val = H.restrictions patch inside F x := rfl

/-- Theorem 20.22. A publicly matching family of local solutions comes
from one and only one global solution exactly when matching is faithful. -/
theorem faithful_iff_unique_gluing (cover : ∀ v, ∃ i, v ∈ patch i)
    {P : Pair I → Type p} (u : ∀ d, Overlap D patch d → P d) :
    (H.shared patch inside).Faithful F u ↔
      ∀ x ∈ (H.shared patch inside).published F u,
        ∃! y : H.solutions patch inside F, H.restrictions patch inside F y = x := by
  rw [Shared.faithful_iff]
  constructor
  · intro h x hx
    let g := H.gluing patch inside F cover
    let t : (H.shared patch inside).actual F := ⟨x, h x hx⟩
    refine ⟨g.symm t, congrArg Subtype.val (g.apply_symm_apply t), ?_⟩
    intro y hy
    exact g.injective ((Subtype.ext hy : g y = t).trans (g.apply_symm_apply t).symm)
  · intro h x hx
    obtain ⟨y, rfl, -⟩ := h x hx
    exact H.restrictions_actual patch inside F y

end SHIGURE.LocalVisibility.Rules
