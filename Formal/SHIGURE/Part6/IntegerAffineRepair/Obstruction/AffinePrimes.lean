import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.PrimePowers
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Tests

/-! # Comparing the two tests on an unknown affine right hand side

## Implementation notes

Section 21.12. Membership in the rational image at every input can
be tested on the original rows of (21.16) at the origin and along
the directions. This permits the congruences of Theorem C.5 at an
unknown input to be decided from the residue observations of Theorem
21.25 alone. At no point is the constant part of the right hand side
included among the unknown readings.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q n : ℕ} (D : Mat ℤ q p) (B : Mat ℤ q n) (b₀ : Fin q → ℤ)
local notation "M" => IntegerRegulator.modulus D
local notation "prime" => IntegerRegulator.primePart (M)

/-- On any rationally feasible input, the Boolean test on the actual
residue replies decides the full list of prime power congruences. -/
theorem passes_iff_primes (v : Fin n → ℤ) (hf : free D (b₀ + B *ᵥ v) = 0) :
    passes D b₀ (residueReading D B v) = true ↔
      ∀ j : (M).primeFactors, ∃ x : Fin p → ZMod (prime j),
        D.map (Int.castRingHom _) *ᵥ x = fun i => ((b₀ + B *ᵥ v) i : ZMod (prime j)) := by
  rw [passes_iff_feasible _ _ _ _ hf, feasible_iff_free_and_primes, and_iff_right hf]

variable (v₀ : Fin n → ℤ) (N : Submodule ℤ (Fin n → ℤ))

/-- Theorem 21.25. Its two row conditions are precisely rational
feasibility throughout the translated input lattice. -/
theorem rational_family_iff_rows :
    (∀ v ∈ N, ∃ x : Fin p → ℚ, D.map (Int.castRingHom ℚ) *ᵥ x =
      fun i => ((b₀ + B *ᵥ (v₀ + v)) i : ℚ)) ↔
      (∀ i : Fin q, rank D ≤ i.val → (U D *ᵥ (b₀ + B *ᵥ v₀)) i = 0) ∧
        ∀ v ∈ N, ∀ i : Fin q, rank D ≤ i.val → ((U D * B) *ᵥ v) i = 0 := by
  rw [← free_family_iff_rows]
  exact forall_congr' fun _ => forall_congr' fun _ => (free_eq_zero_iff_rational _ _).symm

/-- All prime power congruences at the unknown right hand side are
decided by the observed residues on this translate. -/
theorem primes_sufficient (h₀ : free D (b₀ + B *ᵥ v₀) = 0)
    (hN : ∀ v ∈ N, free D (B *ᵥ v) = 0) :
    Query.Sufficient (fun v : {x // x - v₀ ∈ N} => residueReading D B v.val)
      (fun v => ∀ j : (M).primeFactors, ∃ x : Fin p → ZMod (prime j),
        D.map (Int.castRingHom _) *ᵥ x = fun i => ((b₀ + B *ᵥ v.val) i : ZMod (prime j))) := by
  have hf (v : {x // x - v₀ ∈ N}) : free D (b₀ + B *ᵥ v.val) = 0 := by
    have h := (free_family_iff D B b₀ v₀ N).mpr ⟨h₀, hN⟩ _ v.property
    rwa [add_comm v₀, sub_add_cancel] at h
  intro v w h
  apply propext
  dsimp only at h ⊢
  rw [← passes_iff_primes D B b₀ _ (hf v), ← passes_iff_primes D B b₀ _ (hf w), h]

end SHIGURE.IntegerAffineRepair.Obstruction
