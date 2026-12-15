import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinBasic

/-! # The constant summand of the augmented horizontal complex (C.1)

Two consecutive alternating sums on constant labels add to the identity.
Thus lifting the augmentation of a cycle one degree higher gives a primitive
of its projection to the section.
-/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open Finset
universe u
variable (R : Type u) [CommRing R] {X : ℕ → Type u} {Y : Type u}
  (d : ∀ n : ℕ, ℕ → X (n+1) → X n)
  {a : ∀ n, X n → Y}

/-- The splitting of labels in a C.1 retraction persists under linearization. -/
theorem push_aug_section (r : Retraction d a) (n : ℕ) (x : Y →₀ R) :
    push R (a n) (push R (r.s n) x) = x := by
  rw [push_push, show a n ∘ r.s n = id from funext (r.split n), push_id]

/-- Each horizontal augmentation in C.1 is onto via the linearized section. -/
theorem push_aug_surjective (r : Retraction d a) (n : ℕ) :
    Function.Surjective (push R (a n)) :=
  fun x => ⟨push R (r.s n) x, push_aug_section R d r n x⟩

/-- After augmentation, all horizontal faces of the C.1 retraction agree. -/
theorem push_aug_boundary (r : Retraction d a) (n : ℕ) (x : X (n+1) →₀ R) :
    push R (a n) (boundary R d n x) =
      ∑ i ∈ range (n+2), (-1 : ℤ) ^ i • push R (a (n+1)) x := by
  rw [boundary_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : a n ∘ d n i = a (n+1) := funext (r.aug n i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [map_zsmul, push_push, h]

/-- The two faces from degree one cancel under the C.1 augmentation. -/
theorem push_aug_boundary_zero (r : Retraction d a) (x : X 1 →₀ R) :
    push R (a 0) (boundary R d 0 x) = 0 := by
  rw [push_aug_boundary R d r]
  simp [Finset.sum_range_succ]

/-- Every horizontal face sends a lifted label to its lift one degree lower. -/
theorem boundary_push_section (r : Retraction d a) (n : ℕ) (x : Y →₀ R) :
    boundary R d n (push R (r.s (n+1)) x) =
      ∑ i ∈ range (n+2), (-1 : ℤ) ^ i • push R (r.s n) x := by
  rw [boundary_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : d n i ∘ r.s (n+1) = r.s n := funext (r.face n i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [push_push, h]

/-- C.1, positive degrees. The constant component of a horizontal cycle has
a primitive given by the section in the next degree. -/
theorem section_boundary (r : Retraction d a) (n : ℕ) (x : X (n+1) →₀ R)
    (hx : boundary R d n x = 0) :
    ∃ y, boundary R d (n+1) y = push R (r.s (n+1) ∘ a (n+1)) x := by
  have hz := congrArg (push R (r.s (n+1))) (push_aug_boundary R d r n x)
  simp only [hx, map_zero, map_sum, map_zsmul] at hz
  refine ⟨push R (r.s (n+2)) (push R (a (n+1)) x), ?_⟩
  rw [boundary_push_section R d r, Finset.sum_range_succ' _ (n+2)]
  simp only [pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, ← hz, neg_zero,
    pow_zero, one_smul, zero_add]
  exact push_push R _ _ _

end SHIGURE.Transitivity.Prism
