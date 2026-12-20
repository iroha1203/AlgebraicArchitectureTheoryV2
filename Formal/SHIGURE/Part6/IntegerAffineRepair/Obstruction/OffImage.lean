import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Modular
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.PrimeCases

/-! # Prime powers off the original family of Example 21.26

## Implementation notes

Keep the same column but allow the second coordinate to move. The
congruence solutions at (0,4) coexist with a nonzero free obstruction.
Conversely one can keep all the invariant-factor residues zero and
choose a free coordinate not divisible by four. In that case even
the congruences fail. Thus the agreement on the given input family
does use its rational image condition.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction.Torsion

open Matrix
local notation "M" => IntegerRegulator.modulus D
local notation "prime" => IntegerRegulator.primePart (M)

/-- A right hand side off the family (v,0) passes every congruence in
the nonempty table, but it has no solution even over the rationals. -/
theorem congruences_without_rational :
    let b : Fin 2 → ℤ := ![0, 4]
    (∀ j : (M).primeFactors, ∃ x : Fin 1 → ZMod (prime j),
      D.map (Int.castRingHom _) *ᵥ x = fun i => (b i : ZMod (prime j))) ∧
      ¬ ∃ x, D.map (Int.castRingHom ℚ) *ᵥ x = fun i => (b i : ℚ) := by
  intro b
  constructor
  · apply (primes_iff_multiple_error _ _).mpr
    refine ⟨0, ![0, 1], ?_⟩
    rw [modulus_eq_four, Matrix.mulVec_zero, sub_zero]
    exact funext (Fin.forall_fin_two.mpr ⟨by decide, by decide⟩)
  · rintro ⟨x, e⟩
    have impossible := congrFun e 1
    norm_num [b, D, Matrix.mulVec, dotProduct] at impossible

/-- With the same column one can also pass all the invariant-factor
residue tests and fail the prime power tests. -/
theorem zero_residues_without_congruences :
    ∃ b, torsion D b = 0 ∧ ¬
      ∀ j : (M).primeFactors, ∃ x : Fin 1 → ZMod (prime j),
        D.map (Int.castRingHom _) *ᵥ x = fun i => (b i : ZMod (prime j)) := by
  have hn := (free_eq_zero_iff_rational D ![0, 4]).not.mpr
    congruences_without_rational.2
  obtain ⟨i, _⟩ := Function.ne_iff.mp hn
  obtain ⟨b, hb⟩ := omega_surjective D (0, fun _ => 1)
  have ht : torsion D b = 0 := congrArg Prod.fst hb
  have hf : free D b = fun _ => 1 := congrArg Prod.snd hb
  refine ⟨b, ht, fun h => ?_⟩
  obtain ⟨w, hw⟩ := ((primes_iff_parts D b).mp h).2
  rw [hf, modulus_eq_four] at hw
  have one := congrFun hw i
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] at one
  omega

end SHIGURE.IntegerAffineRepair.Obstruction.Torsion
