import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianPolynomial
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientExamples

/-! # A smooth point and its nonsmooth first neighbourhood (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing

/-- Specialize the ambient presentation first, before choosing the
reduced point or the infinitesimal neighbourhood. -/
private theorem origin_criterion (S : Type) [CommRing S] [IsLocalRing S]
    [Algebra ℚ S] [Algebra origin S] [IsScalarTower ℚ origin S]
    (h : Function.Surjective (algebraMap origin S)) :
    Algebra.FormallySmooth ℚ S ↔
      ↑(Module.finrank (ResidueField S) (CotangentSpace S)) = ringKrullDim S :=
  polynomial_quotient_iff (fun _ : Unit => (0 : ℚ)) origin h

/-- Compare a quotient before expanding the chosen ideal. -/
private theorem quotient_criterion (I : Ideal origin) [IsLocalRing (origin ⧸ I)] :
    Algebra.FormallySmooth ℚ (origin ⧸ I) ↔
    ↑(Module.finrank (ResidueField (origin ⧸ I)) (CotangentSpace (origin ⧸ I))) =
      ringKrullDim (origin ⧸ I) :=
  origin_criterion _ (Ideal.Quotient.mk_surjective (I := I))

/-- The reduced point at the origin is formally smooth. -/
theorem smooth_origin : Algebra.FormallySmooth ℚ (origin ⧸ maximalIdeal origin) := by
  letI : IsLocalRing (origin ⧸ maximalIdeal origin) :=
    inferInstanceAs (IsLocalRing (ResidueField origin))
  exact (quotient_criterion _).mpr reduced_origin_regular

/-- Its first neighbourhood is not formally smooth. -/
theorem nonsmooth_thickening :
    ¬ Algebra.FormallySmooth ℚ (origin ⧸ (maximalIdeal origin ^ 2)) := by
  obtain ⟨hl, hn⟩ := thickened_origin_not_regular
  exact fun hs => hn ((quotient_criterion _).mp hs)

end SHIGURE.RationalPoint
