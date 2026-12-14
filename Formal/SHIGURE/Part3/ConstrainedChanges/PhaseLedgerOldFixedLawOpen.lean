import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerOldFixedLawLocalization
import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerOldFixedLawRecords

/-! # Points and actual comparisons of the old fixed-law open -/

universe u

noncomputable section
namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory
variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-- Restrict a point along the localization map to read the original fixed-law parameters in Example
8.15. -/
private def restrictOpen (q : OldFixedUnitRing k →ₐ[k] R) : OldFixedRing k →ₐ[k] R where
  toRingHom := q.toRingHom.comp (algebraMap (OldFixedRing k) (OldFixedUnitRing k))
  commutes' a := q.commutes a

/-- A point on the old-law unit locus in Example 8.15 sends 0 = 1 to the test algebra, forcing it to
be trivial. -/
private theorem point_subsingleton (q : OldFixedUnitRing k →ₐ[k] R) : Subsingleton R := by
  letI := oldFixedUnitRing_subsingleton k
  exact subsingleton_of_zero_eq_one
    ((map_zero q).symm.trans ((congrArg q (Subsingleton.elim 0 1)).trans (map_one q)))

/-- Use triviality of the test algebra forced by an old-law open point to recover both unit
witnesses in Example 8.15. -/
private def readOpen (q : OldFixedUnitRing k →ₐ[k] R) : OldFixedUnitCandidate R := by
  letI := point_subsingleton k R q
  refine ⟨oldFixedPoints k R (restrictOpen k R q), ?_, ?_⟩
  · rw [Subsingleton.elim (((oldFixedPoints k R) (restrictOpen k R q)).val.delta) (1 : R)]
    exact isUnit_one
  · rw [Subsingleton.elim (((oldFixedPoints k R) (restrictOpen k R q)).val.mu) (1 : R)]
    exact isUnit_one

/-- Construct the inverse point for the old-law open of Example 8.15 when the test algebra is the
zero ring. -/
private def writeOpen [Subsingleton R] : OldFixedUnitRing k →ₐ[k] R where
  toFun := fun _ => 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _
  commutes' _ := Subsingleton.elim _ _

/-- The localized points are precisely fixed-law candidates satisfying both unit tests. -/
def oldFixedOpenPoints : (OldFixedUnitRing k →ₐ[k] R) ≃ OldFixedUnitCandidate R where
  toFun := readOpen k R
  invFun p := by
    letI := oldFixedUnitCandidate_subsingleton R p
    exact writeOpen k R
  left_inv q := by
    letI := point_subsingleton k R q
    exact AlgHom.ext fun _ => Subsingleton.elim _ _
  right_inv p := by
    letI := oldFixedUnitCandidate_subsingleton R p
    exact Subtype.ext (Subtype.ext (Parameters.ext
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)))

/-- The zero test algebra has a point even though the scheme has no underlying points. -/
theorem oldFixedOpen_zero_test_point [Subsingleton R] : Nonempty (OldFixedUnitRing k →ₐ[k] R) :=
  ⟨writeOpen k R⟩

/-- Localized points recover the actual old-law finish records and all their comparisons. -/
def oldFixedOpenRecordEquiv :
    (oldFixedAdmissible R (fun p => IsUnit p.delta ∧ IsUnit p.mu)).FullSubcategory ≌
      Discrete (OldFixedUnitRing k →ₐ[k] R) :=
  (oldFixedRecordEquiv R _).trans (Discrete.equivalence (oldFixedOpenPoints k R).symm)
end SHIGURE.ConstrainedChanges.PhaseLedger
