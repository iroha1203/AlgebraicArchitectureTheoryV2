import Formal.SHIGURE.Part6.LocalVisibilityGluing.Visibility
import Mathlib.Algebra.Module.Submodule.Range

/-! # Visibility of an affine residual

Setting 20.18 and the kernel test of Theorem 20.19.

## Implementation notes

The candidate type is a subtype of the state space. Its elements are
points of the translated image, so repeated parameters do not duplicate
states. We use linear maps on modules over any commutative ring. The
finite matrices in (20.5) act by their standard multiplication maps.
-/

namespace SHIGURE.LocalVisibility

universe r t x o z
variable {R : Type r} [CommRing R]
variable {T : Type t} [AddCommGroup T] [Module R T]
variable {X : Type x} [AddCommGroup X] [Module R X]
variable {O : Type o} [AddCommGroup O] [Module R O]
variable {Z : Type z} [AddCommGroup Z] [Module R Z]
variable (x₀ : X) (A : T →ₗ[R] X)

/-- The translated image in (20.5). -/
def affine : Set X := Set.range fun t => x₀ + A t

/-- Membership API for changes in (20.5). -/
theorem mem_affine (x : X) : x ∈ affine x₀ A ↔ ∃ t, x₀ + A t = x := Iff.rfl

/-- The same state is represented by every parameter in its fiber. -/
def point (t : T) : affine x₀ A := ⟨x₀ + A t, t, rfl⟩

/-- Equality of two states in terms of their changes. -/
theorem point_eq_iff (t t' : T) : point x₀ A t = point x₀ A t' ↔ A t = A t' :=
  Subtype.ext_iff.trans (add_right_inj x₀)

/-- Every allowed state has a parameter, including when `A` has a kernel. -/
theorem point_surjective : Function.Surjective (point x₀ A) := by
  rintro ⟨_, t, rfl⟩
  exact ⟨t, rfl⟩

/-- The reference state belongs to the orbit via the zero parameter. -/
theorem point_zero : (point x₀ A 0).val = x₀ := by
  change x₀ + A 0 = x₀
  rw [map_zero, add_zero]

/-- The public linear reading in (20.5) restricted to reached states. -/
def reading (B : X →ₗ[R] O) (x : affine x₀ A) : O := B x.val

/-- The full residual in (20.5), including its specified constant. -/
def residual (L : X →ₗ[R] Z) (c : Z) (x : affine x₀ A) : Z := L x.val - c

/-- A reading on a translated parameter separates its base and direction. -/
theorem reading_point (B : X →ₗ[R] O) (t : T) :
    reading x₀ A B (point x₀ A t) = B x₀ + B.comp A t :=
  map_add B _ _

/-- The affine increment of the residual is linear in the change parameter. -/
theorem residual_point (L : X →ₗ[R] Z) (c : Z) (t : T) :
    residual x₀ A L c (point x₀ A t) = L x₀ - c + L.comp A t := by
  change L (x₀ + A t) - c = L x₀ - c + L (A t)
  rw [map_add, add_sub_right_comm]

/-- The actual public image in Theorem 20.19. -/
theorem range_reading (B : X →ₗ[R] O) :
    Set.range (reading x₀ A B) = affine (B x₀) (B.comp A) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨t, rfl⟩ := point_surjective x₀ A x
    exact ⟨t, (reading_point x₀ A B t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨point x₀ A t, reading_point x₀ A B t⟩

/-- The remark following Theorem 20.19. Redundant directions disappear
from both linear maps, regardless of visibility. -/
theorem redundant_direction (B : X →ₗ[R] O) (L : X →ₗ[R] Z) {t : T} (h : A t = 0) :
    B.comp A t = 0 ∧ L.comp A t = 0 := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h, map_zero, map_zero]
  exact ⟨rfl, rfl⟩

/-- Kernel inclusion transports equality of readings to equality of
linear outputs, by taking a difference of parameters. -/
theorem eq_of_ker_le {B : T →ₗ[R] O} {L : T →ₗ[R] Z}
    (h : LinearMap.ker B ≤ LinearMap.ker L) {s t : T} (he : B s = B t) :
    L s = L t := by
  have hst : s - t ∈ LinearMap.ker B := by
    rw [LinearMap.mem_ker, map_sub, he, sub_self]
  have hL := LinearMap.mem_ker.mp (h hst)
  rwa [map_sub, sub_eq_zero] at hL

/-- Theorem 20.19. Local visibility is equivalent to (20.6) over any
commutative ring, with no injectivity requirement on the parameter map. -/
theorem affine_visible_iff (B : X →ₗ[R] O) (L : X →ₗ[R] Z) (c : Z) :
    Visible (reading x₀ A B) (residual x₀ A L c) ↔
      LinearMap.ker (B.comp A) ≤ LinearMap.ker (L.comp A) := by
  rw [visible_iff]
  constructor
  · intro h t ht
    have hr : reading x₀ A B (point x₀ A t) = reading x₀ A B (point x₀ A 0) := by
      rw [reading_point, reading_point, LinearMap.mem_ker.mp ht, map_zero]
    have he := h hr
    rwa [residual_point, residual_point, add_right_inj, map_zero] at he
  · intro h x y hr
    obtain ⟨s, rfl⟩ := point_surjective x₀ A x
    obtain ⟨t, rfl⟩ := point_surjective x₀ A y
    rw [reading_point, reading_point, add_right_inj] at hr
    rw [residual_point, residual_point, eq_of_ker_le h hr]

/-- The pair in Proposition 20.26 produced by any failing direction. -/
theorem affine_bad_pair (B : X →ₗ[R] O) (L : X →ₗ[R] Z) (c : Z) {t : T}
    (hr : B.comp A t = 0) (he : L.comp A t ≠ 0) :
    reading x₀ A B (point x₀ A 0) = reading x₀ A B (point x₀ A t) ∧
      residual x₀ A L c (point x₀ A 0) ≠ residual x₀ A L c (point x₀ A t) := by
  constructor
  · rw [reading_point, reading_point, hr, map_zero]
  · intro h
    rw [residual_point, residual_point, add_right_inj, map_zero] at h
    exact he h.symm

end SHIGURE.LocalVisibility
