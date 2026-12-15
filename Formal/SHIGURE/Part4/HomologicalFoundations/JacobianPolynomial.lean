import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianAmbient
import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianCriterion
import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianResidue

/-! # The local algebraic criterion at a rational point (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing
variable {k ι : Type*} [Field k] [Finite ι] (x : ι → k)
  (P : Type*) [CommRing P] [Algebra k P] [Algebra (MvPolynomial ι k) P]
  [IsScalarTower k (MvPolynomial ι k) P] [IsLocalization.AtPrime P (pointIdeal x)]
  {S : Type*} [CommRing S] [IsLocalRing S] [Algebra k S] [Algebra P S] [IsScalarTower k P S]

include x in
/-- The local Jacobian criterion of C.2 specialized to a polynomial
presentation at a rational point. The only input on the relations is that
the indicated map from the polynomial local ring is surjective. -/
theorem polynomial_quotient_iff (h : Function.Surjective (algebraMap P S)) :
    Algebra.FormallySmooth k S ↔
      ↑(Module.finrank (ResidueField S) (CotangentSpace S)) = ringKrullDim S := by
  letI := IsLocalization.AtPrime.isLocalRing P (pointIdeal x)
  letI := IsLocalization.isNoetherianRing (pointIdeal x).primeCompl P inferInstance
  obtain ⟨hs, hf, hg⟩ := polynomial_local_properties (pointIdeal x).primeCompl P
  exact formallySmooth_iff_regular k h (residue_bijective (local_evaluation x P) h)
    (polynomial_local_regular x P)

end SHIGURE.RationalPoint
