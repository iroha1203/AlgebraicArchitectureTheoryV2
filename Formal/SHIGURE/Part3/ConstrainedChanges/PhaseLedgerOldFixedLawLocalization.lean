import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerOldFixedLawScheme

/-! # Inverting the two evaluated coordinates of the fixed-law scheme -/

universe u

noncomputable section
namespace SHIGURE.ConstrainedChanges.PhaseLedger

open AlgebraicGeometry

variable (k R : Type u) [CommRing k] [CommRing R]

/-- The evaluated product delta times mu in the three-variable affine ring. -/
def oldFixedDenominator : OldFixedRing k := Ideal.Quotient.mk _ (MvPolynomial.X 0 * MvPolynomial.X 1)

/-- The distinguished open of the full old-law candidate scheme. -/
abbrev OldFixedUnitRing := Localization.Away (oldFixedDenominator k)

/-- The open inherits the original coefficient map through the affine coordinate ring. -/
instance oldFixedUnitAlgebra : Algebra k (OldFixedUnitRing k) :=
  ((algebraMap (OldFixedRing k) (OldFixedUnitRing k)).comp (algebraMap k (OldFixedRing k))).toAlgebra

/-- The old closure equation and the two invertible coordinates force the localized ring to be zero. -/
theorem oldFixedUnitRing_subsingleton : Subsingleton (OldFixedUnitRing k) := by
  have hz : oldFixedDenominator k = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.subset_span
    simp only [Set.mem_singleton_iff, oldFixedResidual, mul_comm]
  have hu := IsLocalization.Away.algebraMap_isUnit (S := OldFixedUnitRing k) (oldFixedDenominator k)
  exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp (by simpa only [hz, map_zero] using hu))

/-- The full old-law candidate scheme with both coordinates invertible is empty over every base ring. -/
theorem oldFixedUnitScheme_empty : IsEmpty (Spec (CommRingCat.of (OldFixedUnitRing k))) := by
  letI := oldFixedUnitRing_subsingleton k
  change IsEmpty (PrimeSpectrum (OldFixedUnitRing k))
  infer_instance

/-- The evaluation test keeps both original named coefficients invertible. -/
abbrev OldFixedUnitCandidate := {p : OldFixedCandidate R // IsUnit p.val.delta ∧ IsUnit p.val.mu}

/-- A candidate satisfying the fixed Law and the evaluation test forces its test algebra to be zero. -/
theorem oldFixedUnitCandidate_subsingleton (p : OldFixedUnitCandidate R) : Subsingleton R := by
  have hu := p.property.2.mul p.property.1
  rw [(oldFixedLaw_total_iff R p.val.val).mp p.val.property] at hu
  exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hu)

/-- Zero transfer is legal with arbitrary compaction and interpolation coefficients. -/
theorem oldFixedLaw_zero_delta (mu rho : R) : OldFixedLawTotal R ⟨0, mu, rho⟩ :=
  (oldFixedLaw_total_iff R _).mpr (mul_zero mu)

/-- Even the repaired interpolation coefficient fails the old Law when both coefficients are one. -/
theorem rational_repaired_oldFixed_rejected : ¬ OldFixedLawTotal ℚ ⟨1, 1, 1⟩ := by
  intro h
  have hzero : (1 : ℚ) * 1 = 0 := (oldFixedLaw_total_iff ℚ _).mp h
  exact one_ne_zero (by simpa only [one_mul] using hzero)

end SHIGURE.ConstrainedChanges.PhaseLedger
