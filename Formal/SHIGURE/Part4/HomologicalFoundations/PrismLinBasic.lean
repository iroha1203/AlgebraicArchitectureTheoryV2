import Formal.SHIGURE.Part4.HomologicalFoundations.PrismHorizontal
import Mathlib.LinearAlgebra.Finsupp.Defs

/-! # Linearizing the horizontal faces of relative forms (C.1)

## Implementation notes

The general face family d need not come with degeneracies, and Step uses
only face relations. We thus compute the two alternating sums directly
on free modules, without requiring a simplicial object for the general
argument. On the actual rows, labelModule supplies the simplicial object
and boundary_eq identifies the differential with mathlib's alternating
face differential.
-/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open Finset
universe u
variable (R : Type u) [CommRing R] {X : ℕ → Type u} {Y : Type u}
  (d : ∀ n : ℕ, ℕ → X (n+1) → X n)
  {a : ∀ n, X n → Y}

/-- Linearization along a function of labels, adding coefficients when labels coincide. -/
abbrev push {I J : Type u} (f : I → J) : (I →₀ R) →ₗ[R] (J →₀ R) :=
  Finsupp.lmapDomain R R f

/-- Linearization of a generator. -/
theorem push_single {I J : Type u} (f : I → J) (i : I) (r : R) :
    push R f (Finsupp.single i r) = Finsupp.single (f i) r :=
  Finsupp.mapDomain_single

/-- Two successive changes of labels act by their composite. -/
theorem push_push {I J K : Type u} (g : J → K) (f : I → J) (x : I →₀ R) :
    push R g (push R f x) = push R (g ∘ f) x :=
  (LinearMap.congr_fun (Finsupp.lmapDomain_comp R R f g) x).symm

/-- Identity relabelling preserves coefficients. -/
theorem push_id {I : Type u} (x : I →₀ R) : push R id x = x :=
  LinearMap.congr_fun (Finsupp.lmapDomain_id R R) x

/-- The alternating sum of the linearized faces. -/
def boundary (n : ℕ) : (X (n+1) →₀ R) →ₗ[R] (X n →₀ R) :=
  ∑ j ∈ range (n+2), (-1 : ℤ) ^ j • push R (d n j)

/-- Boundary on a linear combination of labels. -/
theorem boundary_apply (n : ℕ) (x : X (n+1) →₀ R) :
    boundary R d n x = ∑ j ∈ range (n+2), (-1 : ℤ) ^ j • push R (d n j) x := by
  simp only [boundary, LinearMap.sum_apply, LinearMap.smul_apply]

/-- In degree zero the alternating sum consists of two faces. -/
theorem boundary_zero (x : X 1 →₀ R) :
    boundary R d 0 x = push R (d 0 0) x - push R (d 0 1) x := by
  simp [boundary, Finset.sum_range_succ, sub_eq_add_neg]

/-- The alternating sum of one prism's pieces. -/
def sweep {F G : ∀ n, X n → X n} (p : Step d F G) (n : ℕ) :
    (X n →₀ R) →ₗ[R] (X (n+1) →₀ R) :=
  ∑ i ∈ range (n+1), (-1 : ℤ) ^ i • push R (p.h n i)

/-- Sweep on a linear combination of labels. -/
theorem sweep_apply {F G : ∀ n, X n → X n} (p : Step d F G) (n : ℕ) (x : X n →₀ R) :
    sweep R d p n x = ∑ i ∈ range (n+1), (-1 : ℤ) ^ i • push R (p.h n i) x := by
  simp only [sweep, LinearMap.sum_apply, LinearMap.smul_apply]

/-- In degree zero the prism gives a preimage of the endpoint difference. -/
theorem sweep_zero {F G : ∀ n, X n → X n} (p : Step d F G) (x : X 0 →₀ R) :
    boundary R d 0 (sweep R d p 0 x) = push R (F 0) x - push R (G 0) x := by
  rw [boundary_zero]
  simp only [sweep, Nat.zero_add, Finset.sum_range_one, pow_zero, one_smul, push, ← LinearMap.comp_apply,
    ← Finsupp.lmapDomain_comp, show d 0 0 ∘ p.h 0 0 = F 0 from funext (p.start 0),
    show d 0 1 ∘ p.h 0 0 = G 0 from funext (p.finish 0)]

end SHIGURE.Transitivity.Prism
