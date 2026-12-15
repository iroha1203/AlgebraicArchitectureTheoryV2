import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Smooth.Local

/-! # The ambient polynomial ring in the local Jacobian criterion (C.2) -/

namespace SHIGURE.RationalPoint

/-- For the local Jacobian criterion in Lemma C.2, the coordinate differentials
give a finite basis after localization. The finite set of variables comes from
the ambient affine space, and the argument works for any multiplicative set. -/
theorem polynomial_local_properties {k ι : Type*} [Field k] [Finite ι]
    (M : Submonoid (MvPolynomial ι k)) (P : Type*) [CommRing P] [Algebra k P]
    [Algebra (MvPolynomial ι k) P] [IsScalarTower k (MvPolynomial ι k) P]
    [IsLocalization M P] :
    Algebra.FormallySmooth k P ∧ Module.Free P Ω[P⁄k] ∧ Module.Finite P Ω[P⁄k] := by
  haveI : Algebra.FormallySmooth (MvPolynomial ι k) P :=
    Algebra.FormallySmooth.of_isLocalization M
  let b := (KaehlerDifferential.mvPolynomialBasis k ι).ofIsLocalizedModule P M
    (KaehlerDifferential.map k k (MvPolynomial ι k) P)
  exact ⟨Algebra.FormallySmooth.comp k (MvPolynomial ι k) P,
    Module.Free.of_basis b, Module.Finite.of_basis b⟩

end SHIGURE.RationalPoint
