import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # The principal open cover in Example 12.8 -/

noncomputable section
namespace SHIGURE.Alternating


open PrimeSpectrum

/-- The underlying subset of the basic open with the given denominator. -/
def domain (d : ℤ) : Set (PrimeSpectrum ℤ) := basicOpen d

/-- The Bezout identity 3 − 2 = 1 ensures that the two members cover. -/
theorem covers : domain 2 ∪ domain 3 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  change 2 ∉ p.asIdeal ∨ 3 ∉ p.asIdeal
  by_contra! h
  have h1 : (1 : ℤ) ∈ p.asIdeal :=
    (show (3 : ℤ) - 2 = 1 by decide) ▸ p.asIdeal.sub_mem h.2 h.1
  exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- The overlap is the principal open where both denominators are units. -/
theorem meet : domain 2 ∩ domain 3 = domain 6 :=
  congrArg (fun O : TopologicalSpace.Opens (PrimeSpectrum ℤ) => (O : Set (PrimeSpectrum ℤ))) (basicOpen_mul (2 : ℤ) 3).symm

end SHIGURE.Alternating
