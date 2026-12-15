import Mathlib.RingTheory.Smooth.Local

/-! # Linear part of a local relation at a rational point (C.2) -/

namespace SHIGURE.RationalPoint
open TensorProduct IsLocalRing KaehlerDifferential
variable (k : Type*) [Field k] {P : Type*} [CommRing P] [Algebra k P]
  [Algebra.FormallySmooth k P] {K : Type*} [Field K] [Algebra k K] [Algebra P K]
  [IsScalarTower k P K]

/-- The residue field of a rational point is formally smooth over the base.
The conormal map of the ambient presentation of this field is injective. -/
theorem rational_injective (h : Function.Surjective (algebraMap P K))
    (hr : Function.Bijective (algebraMap k K)) :
    Function.Injective (kerCotangentToTensor k P K) := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k K) hr
  letI : Algebra.FormallySmooth k K := .of_equiv e
  exact (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff h).mpr inferInstance

/-- At a rational point an equation vanishing there has zero differential
in the fibre precisely if it vanishes to order at least two. -/
theorem differential_zero_iff [IsLocalRing P] (h : Function.Surjective (algebraMap P K))
    (hr : Function.Bijective (algebraMap k K))
    (x : P) (hx : algebraMap P K x = 0) :
    (1 : K) ⊗ₜ[P] D k P x = 0 ↔ x ∈ maximalIdeal P ^ 2 := by
  let m := RingHom.ker (algebraMap P K)
  have hm : m = maximalIdeal P :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ h)
  let y : m := ⟨x, hx⟩
  rw [← hm]
  exact ((congrArg (· = 0) (kerCotangentToTensor_toCotangent k P K y).symm).to_iff).trans
    ((map_eq_zero_iff _ (rational_injective k h hr)).trans (m.toCotangent_eq_zero y))

end SHIGURE.RationalPoint
