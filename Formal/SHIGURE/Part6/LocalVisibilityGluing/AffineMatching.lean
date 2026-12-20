import Formal.SHIGURE.Part6.LocalVisibilityGluing.AffineVisibility
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Gluing
import Mathlib.LinearAlgebra.Pi

/-! # Matching affine families on a coordinate cover

Theorem 20.22, affine part.

## Implementation notes

A block diagonal map acts on a dependent product, retaining the original
indices of each block. We first compare actual and published membership
using the differences of the two restrictions. This step requires no
base solution. We then form the difference map from the coordinates of
the overlap itself, and specialize the affine test at an exact base.
-/

namespace SHIGURE.LocalVisibility

universe r i e x w p y t
variable {R : Type r} [CommRing R] {I : Type i} {E : Type e}

/-- The block diagonal map in Theorem 20.22, acting in the given local
coordinates. This constructs both the solution map and the shared reading. -/
def block {U : I → Type t} {Y : I → Type y}
    [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]
    (T : ∀ i, U i →ₗ[R] Y i) : (∀ i, U i) →ₗ[R] (∀ i, Y i) :=
  LinearMap.pi fun i => (T i).comp (LinearMap.proj i)

/-- Each block contributes precisely its own component. -/
theorem block_apply {U : I → Type t} {Y : I → Type y}
    [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]
    (T : ∀ i, U i →ₗ[R] Y i) (z : ∀ i, U i) (i : I) :
    block T z i = T i (z i) := rfl

/-- Affine presentations of the individual solution sets give the stated
product presentation, including redundant parameter maps. -/
theorem range_family_eq_affine {X : I → Type x} {U : I → Type t} {Y : I → Type y}
    [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]
    (f : ∀ i, X i → Y i) (a : ∀ i, Y i) (T : ∀ i, U i →ₗ[R] Y i)
    (h : ∀ i, Set.range (f i) = affine (a i) (T i)) :
    Set.range (fun x : ∀ i, X i => fun i => f i (x i)) = affine a (block T) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    have hx (i : I) : ∃ t, a i + T i t = f i (x i) := by
      change f i (x i) ∈ affine (a i) (T i)
      rw [← h]
      exact Set.mem_range_self (x i)
    exact ⟨fun i => (hx i).choose, funext fun i => (hx i).choose_spec⟩
  · rintro ⟨z, rfl⟩
    have hz (i : I) : ∃ x, f i x = a i + T i (z i) := by
      change a i + T i (z i) ∈ Set.range (f i)
      rw [h]
      exact ⟨z i, rfl⟩
    exact ⟨fun i => (hz i).choose, funext fun i => (hz i).choose_spec⟩

section Affine

variable {Y : Type y} [AddCommGroup Y] [Module R Y]
variable {T : Type t} [AddCommGroup T] [Module R T]
variable {W : Type w} [AddCommGroup W] [Module R W]
variable {P : Type p} [AddCommGroup P] [Module R P]

/-- Equation (20.8) for a translated image with an exact base point. -/
theorem affine_match_iff (a : Y) (B : T →ₗ[R] Y) (H : Y →ₗ[R] W)
    (Q : W →ₗ[R] P) (ha : H a = 0) :
    (∀ y ∈ affine a B, Q (H y) = 0 → H y = 0) ↔
      LinearMap.ker (Q.comp (H.comp B)) ≤ LinearMap.ker (H.comp B) := by
  constructor
  · intro h t ht
    have he : H (a + B t) = H (B t) := by rw [map_add, ha, zero_add]
    exact he.symm.trans (h (a + B t) ⟨t, rfl⟩ (by rw [he]; exact ht))
  · rintro h _ ⟨t, rfl⟩
    change Q (H (a + B t)) = 0 → H (a + B t) = 0
    rw [map_add, ha, zero_add]
    exact fun ht => h (show t ∈ LinearMap.ker (Q.comp (H.comp B)) from ht)

end Affine

namespace Shared

variable {X : I → Type x} {W : E → Type w} [∀ d, AddCommGroup (W d)]
variable (S : Shared X W) (F : ∀ i, Set (X i))

/-- Actual differences of the two overlap values supplied by a solution family. -/
def difference (x : ∀ i, F i) (d : E) : W d :=
  S.first d (x (S.left d)).val - S.second d (x (S.right d)).val

/-- The uncompressed test in (20.7) is vanishing of all actual differences. -/
theorem mem_actual_iff_difference (x : ∀ i, F i) :
    x ∈ S.actual F ↔ S.difference F x = 0 :=
  ⟨fun h => funext fun d => sub_eq_zero.mpr (h d),
    fun h d => sub_eq_zero.mp (congrFun h d)⟩

variable [∀ d, Module R (W d)] {P : E → Type p}
variable [∀ d, AddCommGroup (P d)] [∀ d, Module R (P d)] (Q : ∀ d, W d →ₗ[R] P d)

/-- The compressed test in (20.7) is vanishing after the block diagonal
linear public reading. -/
theorem mem_published_iff_difference (x : ∀ i, F i) :
    x ∈ S.published F (fun d => Q d) ↔ block Q (S.difference F x) = 0 := by
  rw [S.mem_published, funext_iff]
  apply forall_congr'
  intro d
  rw [block_apply, difference, map_sub, Pi.zero_apply, sub_eq_zero]

variable {Y : Type y} [AddCommGroup Y] [Module R Y]
variable {T : Type t} [AddCommGroup T] [Module R T]

/-- The affine comparison before selecting an exact base. The two display
hypotheses say which points represent the product, and how the difference
map acts on those points. No solvability condition enters the test. -/
theorem faithful_iff_affine (f : (∀ i, F i) → Y) (a : Y) (B : T →ₗ[R] Y)
    (H : Y →ₗ[R] (∀ d, W d)) (hF : Set.range f = affine a B)
    (hH : ∀ x, H (f x) = S.difference F x) :
    S.Faithful F (fun d => Q d) ↔ ∀ y ∈ affine a B, block Q (H y) = 0 → H y = 0 := by
  rw [S.faithful_iff, ← hF]
  constructor
  · rintro h _ ⟨x, rfl⟩
    rw [hH, ← S.mem_published_iff_difference F Q, ← S.mem_actual_iff_difference]
    exact h x
  · intro h x hx
    apply (S.mem_actual_iff_difference F x).mpr
    rw [← hH]
    exact h (f x) ⟨x, rfl⟩ (by rw [hH]; exact (S.mem_published_iff_difference F Q x).mp hx)

/-- Test a given represented family at its original parameter. This form
also applies to a computed family in Proposition 20.26, without reselecting
any of its parameters. -/
theorem tests_at_parameter (f : (∀ i, F i) → Y) (a : Y) (B : T →ₗ[R] Y)
    (H : Y →ₗ[R] (∀ d, W d)) (hH : ∀ x, H (f x) = S.difference F x)
    (x : ∀ i, F i) (z : T) (hx : f x = a + B z) :
    (x ∈ S.published F (fun d => Q d) ↔ block Q (H (a + B z)) = 0) ∧
    (x ∈ S.actual F ↔ H (a + B z) = 0) := by
  rw [S.mem_published_iff_difference F Q, S.mem_actual_iff_difference, ← hH, hx]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- A point passing just the compressed test gives a family in the set
difference of (20.7), without requiring an exact base. -/
theorem exists_bad_family (f : (∀ i, F i) → Y) (a : Y) (B : T →ₗ[R] Y)
    (H : Y →ₗ[R] (∀ d, W d)) (hF : Set.range f = affine a B)
    (hH : ∀ x, H (f x) = S.difference F x) {z : T}
    (hp : block Q (H (a + B z)) = 0) (he : H (a + B z) ≠ 0) :
    ∃ x ∈ S.published F (fun d => Q d), x ∉ S.actual F ∧ f x = a + B z := by
  have hz : a + B z ∈ Set.range f := by rw [hF]; exact ⟨z, rfl⟩
  obtain ⟨x, hx⟩ := hz
  refine ⟨x, ?_, ?_, hx⟩
  · rwa [S.mem_published_iff_difference F Q, ← hH, hx]
  · rwa [S.mem_actual_iff_difference, ← hH, hx]

end Shared

namespace Rules

variable {V : Type x} [LT I] {D : V → Type w}
variable [∀ v, AddCommGroup (D v)] [∀ v, Module R (D v)]
variable {A : I → Type y} (H : Rules D A) (patch : I → Set V)
variable (inside : ∀ i a, H.support i a ⊆ patch i) (F : ∀ i, Set (H.candidates patch inside i))

/-- The coordinate difference map `H` of (20.8) on the ambient product.
Each row subtracts the two copies of exactly one shared coordinate. -/
def overlapDifference (R : Type r) [CommRing R] [∀ v, Module R (D v)] :
    ((i : I) → (v : patch i) → D v) →ₗ[R] ((p : Pair I) → Overlap D patch p) where
  toFun x p v :=
    x p.val.1 ⟨v.val, v.property.1⟩ - x p.val.2 ⟨v.val, v.property.2⟩
  map_add' x y := by
    funext p v
    exact add_sub_add_comm _ _ _ _
  map_smul' c x := by
    funext p v
    exact (smul_sub c _ _).symm

/-- The solution family is represented by its original local coordinates. -/
def coordinates (x : ∀ i, F i) (i : I) := (x i).val.val

/-- The coordinate difference map computes the differences from the actual
restrictions in Construction 20.21. -/
theorem overlapDifference_coordinates (x : ∀ i, F i) :
    overlapDifference (D := D) patch R (H.coordinates patch inside F x) =
      (H.shared patch inside).difference F x := rfl

variable {P : Pair I → Type p} [∀ d, AddCommGroup (P d)] [∀ d, Module R (P d)]
variable (Q : ∀ d, Overlap D patch d →ₗ[R] P d)

/-- Theorem 20.22 for the product presentation in the text. The overlap
matrix is computed from the cover, and `Q` is assembled block by block.
The only base hypothesis is that its coordinate differences vanish. -/
theorem faithful_iff_ker {T : Type t} [AddCommGroup T] [Module R T]
    (a : (i : I) → (v : patch i) → D v)
    (B : T →ₗ[R] ((i : I) → (v : patch i) → D v))
    (hF : Set.range (H.coordinates patch inside F) = affine a B)
    (ha : overlapDifference (D := D) patch R a = 0) :
    (H.shared patch inside).Faithful F (fun d => Q d) ↔
      LinearMap.ker ((block Q).comp ((overlapDifference (D := D) patch R).comp B)) ≤
        LinearMap.ker ((overlapDifference (D := D) patch R).comp B) :=
  ((H.shared patch inside).faithful_iff_affine F Q _ a B _ hF
    (H.overlapDifference_coordinates (R := R) patch inside F)).trans
      (affine_match_iff _ _ _ _ ha)

/-- With affine local solution sets, form the block diagonal parameter
map of Theorem 20.22 directly from the individual parameter maps. -/
theorem faithful_iff_block_ker {U : I → Type t}
    [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
    (a : (i : I) → (v : patch i) → D v)
    (T : ∀ i, U i →ₗ[R] ((v : patch i) → D v))
    (hF : ∀ i, Set.range (fun x : F i => x.val.val) = affine (a i) (T i))
    (ha : overlapDifference (D := D) patch R a = 0) :
    (H.shared patch inside).Faithful F (fun d => Q d) ↔
      LinearMap.ker ((block Q).comp ((overlapDifference (D := D) patch R).comp (block T))) ≤
        LinearMap.ker ((overlapDifference (D := D) patch R).comp (block T)) :=
  H.faithful_iff_ker patch inside F Q a (block T)
    (range_family_eq_affine (fun i (x : F i) => x.val.val) a T hF) ha

/-- Theorem 20.22. A failing parameter yields the specified family of
points which passes public matching and has no global realization. -/
theorem bad_family_of_direction {T : Type t} [AddCommGroup T] [Module R T]
    (a : (i : I) → (v : patch i) → D v)
    (B : T →ₗ[R] ((i : I) → (v : patch i) → D v))
    (hF : Set.range (H.coordinates patch inside F) = affine a B)
    (ha : overlapDifference (D := D) patch R a = 0) (z : T)
    (hp : block Q (overlapDifference (D := D) patch R (B z)) = 0)
    (he : overlapDifference (D := D) patch R (B z) ≠ 0) :
    ∃ x ∈ (H.shared patch inside).published F (fun d => Q d),
      H.coordinates patch inside F x = a + B z ∧
        ¬ ∃ y, H.restrictions patch inside F y = x := by
  obtain ⟨x, hx, hn, hcoord⟩ := (H.shared patch inside).exists_bad_family F Q
    (H.coordinates patch inside F) a B (overlapDifference (D := D) patch R) hF
    (H.overlapDifference_coordinates patch inside F) (z := z)
    (by rw [map_add, ha, zero_add]; exact hp) (by rw [map_add, ha, zero_add]; exact he)
  refine ⟨x, hx, hcoord, ?_⟩
  rintro ⟨y, rfl⟩
  exact hn (H.restrictions_actual patch inside F y)

end Rules
end SHIGURE.LocalVisibility
