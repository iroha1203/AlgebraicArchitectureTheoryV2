import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinBasic
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinCancel

/-! # The signed sweep of the horizontal prism (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open Finset
universe u
variable (R : Type u) [CommRing R] {X : ℕ → Type u} {Y : Type u}
  (d : ∀ n : ℕ, ℕ → X (n+1) → X n)
  {a : ∀ n, X n → Y}

variable {F G : ∀ n, X n → X n} (p : Step d F G)

/-- A signed entry for the boundary of the prism. -/
def outerTerm (n : ℕ) (x : X (n+1) →₀ R) (i j : ℕ) : X (n+1) →₀ R :=
  (-1 : ℤ)^i • (-1 : ℤ)^j • push R (d (n+1) j ∘ p.h (n+1) i) x

/-- A signed entry for the prism applied to a boundary. -/
def innerTerm (n : ℕ) (x : X (n+1) →₀ R) (i j : ℕ) : X (n+1) →₀ R :=
  (-1 : ℤ)^i • (-1 : ℤ)^j • push R (p.h n i ∘ d n j) x

/-- The first and last terms have opposite signs. -/
theorem ends (n : ℕ) (x : X (n+1) →₀ R) :
    outerTerm R d p n x 0 0 + outerTerm R d p n x (n+1) (n+2) =
      push R (F (n+1)) x - push R (G (n+1)) x := by
  have h (m : ℕ) : (-1 : ℤ)^m * (-1 : ℤ)^m = 1 := by rw [← mul_pow]; simp
  rw [outerTerm, outerTerm, show d (n+1) 0 ∘ p.h (n+1) 0 = F (n+1) from funext (p.start _),
    show d (n+1) (n+2) ∘ p.h (n+1) (n+1) = G (n+1) from funext (p.finish _),
    ← mul_smul, h, one_smul, ← mul_smul, pow_succ _ (n+1), ← mul_assoc, h]
  simp [sub_eq_add_neg]

/-- Face-by-face cancellation leaves the two ends. -/
theorem signed_cancel (n : ℕ) (x : X (n+1) →₀ R) :
    (∑ i ∈ range (n+2), ∑ j ∈ range (n+3), outerTerm R d p n x i j) +
      (∑ i ∈ range (n+1), ∑ j ∈ range (n+2), innerTerm R d p n x i j) =
        push R (F (n+1)) x - push R (G (n+1)) x := by
  refine (cancel_rows (n+1) _ _ ?_ ?_ ?_).trans (ends R d p n x)
  · intro i hi
    rw [outerTerm, outerTerm,
      show d (n+1) (i+1) ∘ p.h (n+1) i = d (n+1) (i+1) ∘ p.h (n+1) (i+1) from
        funext (p.inner _ _ hi), pow_succ _ i, mul_neg_one, neg_smul, neg_smul, neg_neg]
  · intro i j hji hi
    rw [outerTerm, innerTerm,
      show d (n+1) j ∘ p.h (n+1) (i+1) = p.h n i ∘ d n j from
        funext (p.low n i j hji (by omega)), pow_succ, mul_neg_one, neg_smul]
  · intro i j hij hj
    rw [outerTerm, innerTerm,
      show d (n+1) (j+2) ∘ p.h (n+1) i = p.h n i ∘ d n (j+1) from
        funext (p.high n i j hij (by omega)), pow_succ _ (j+1), mul_neg_one, neg_smul, smul_neg]

/-- Expand the boundary applied to a sweep into the first signed array. -/
theorem boundary_sweep (n : ℕ) (x : X (n+1) →₀ R) :
    boundary R d (n+1) (sweep R d p (n+1) x) =
      ∑ i ∈ range (n+2), ∑ j ∈ range (n+3), outerTerm R d p n x i j := by
  rw [sweep_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, boundary_apply, Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [outerTerm]
  rw [push_push]

/-- Expand a sweep applied to a boundary into the second signed array. -/
theorem sweep_boundary (n : ℕ) (x : X (n+1) →₀ R) :
    sweep R d p n (boundary R d n x) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+2), innerTerm R d p n x i j := by
  rw [sweep_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [boundary_apply, map_sum, Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_zsmul, innerTerm]
  rw [push_push]

/-- The signed sweep is a chain homotopy in each positive degree. -/
theorem sweep_succ (n : ℕ) (x : X (n+1) →₀ R) :
    boundary R d (n+1) (sweep R d p (n+1) x) + sweep R d p n (boundary R d n x) =
      push R (F (n+1)) x - push R (G (n+1)) x := by
  rw [boundary_sweep, sweep_boundary, signed_cancel]

/-- A path gives a primitive of the difference on every cycle, including vertices. -/
theorem path_primitive (q : Path d F G) (m : ℕ) (x : X m →₀ R)
    (hx : ∀ n (h : m = n+1), boundary R d n (h ▸ x) = 0) :
    ∃ y, boundary R d m y = push R (F m) x - push R (G m) x := by
  induction q with
  | refl => exact ⟨0, by rw [map_zero, sub_self]⟩
  | tail _ he ih =>
    obtain ⟨s⟩ := he
    obtain ⟨y, hy⟩ := ih
    refine ⟨y + sweep R d s m x, ?_⟩
    rw [map_add, hy]
    cases m with
    | zero => rw [sweep_zero]; abel
    | succ n =>
      have h := sweep_succ R d s n x
      rw [hx n rfl, map_zero, add_zero] at h
      rw [h]
      abel

end SHIGURE.Transitivity.Prism
