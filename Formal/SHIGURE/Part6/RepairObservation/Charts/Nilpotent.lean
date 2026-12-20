import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-! # The nonreduced base in Proposition 21.13

## Implementation notes

The dual numbers give the algebra of pairs representing a constant and the
coefficient of ε modulo ε². We identify the unique prime by testing the first
coordinate. This lets us test the equation at the actual residue field of the
scheme as well as over all coefficient rings, including the original one.
-/

namespace SHIGURE.RepairCharts.ThickPoint

open DualNumber TrivSqZeroExt

variable {k : Type*} [Field k]

/-- The nonzero element erased in the sole residue field in Proposition 21.13. -/
theorem eps_ne_zero : (ε : k[ε]) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg snd h)

/-- Every prime of the dual numbers consists precisely of the elements
with zero constant coordinate. -/
theorem mem_prime (t : PrimeSpectrum k[ε]) (x : k[ε]) :
    x ∈ t.asIdeal ↔ x.fst = 0 := by
  constructor
  · intro hx
    by_contra h
    have hu : IsUnit x := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)
    exact t.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)
  · intro hx
    have h : x * x = 0 := by
      apply TrivSqZeroExt.ext
      · simp [hx]
      · rw [DualNumber.snd_mul, hx]
        simp
    exact (t.isPrime.mem_or_mem (h.symm ▸ t.asIdeal.zero_mem)).elim id id

/-- The affine base in the counterexample of Proposition 21.13 has one point. -/
theorem unique_point (k : Type*) [Field k] : ∃! _ : PrimeSpectrum k[ε], True := by
  obtain ⟨t⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := k[ε])).mpr inferInstance
  refine ⟨t, trivial, fun u _ => ?_⟩
  ext x
  exact (mem_prime u x).trans (mem_prime t x).symm

/-- After any change of coefficients the equation has a solution exactly
when the coefficient of the nonreduced direction has been killed. -/
theorem solve_iff {R : Type*} [CommRing R] (f : k[ε] →+* R) :
    (∃ h : R, 0 * h = f ε) ↔ f ε = 0 := by
  constructor
  · rintro ⟨h, hh⟩
    exact hh.symm.trans (zero_mul _)
  · intro he
    exact ⟨0, (zero_mul _).trans he.symm⟩

/-- A solution exists in the actual residue field at every point. -/
theorem residue_solvable (t : PrimeSpectrum k[ε]) :
    ∃ h : t.asIdeal.ResidueField, 0 * h = algebraMap k[ε] t.asIdeal.ResidueField ε := by
  rw [solve_iff, Ideal.algebraMap_residueField_eq_zero, mem_prime, fst_eps]

/-- The same equation has no solution over the base algebra itself. -/
theorem no_section : ¬ ∃ h : k[ε], 0 * h = ε := by
  rintro ⟨h, hh⟩
  exact eps_ne_zero (hh.symm.trans (zero_mul h))

end SHIGURE.RepairCharts.ThickPoint
