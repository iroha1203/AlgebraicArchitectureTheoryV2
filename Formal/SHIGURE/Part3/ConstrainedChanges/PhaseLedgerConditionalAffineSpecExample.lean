import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerSingleLedgerOperations
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.AffineAlgebraPoints

/-! # Relative affine points of the phase-ledger conditions in Example 8.15

The original finish and fixed-law rings retain the same two evaluated coordinates.
The affine test point is read before constructing the actual single-ledger solution.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open AlgebraicGeometry CategoryTheory
open scoped SHIGURE.ConstrainedChanges.PhaseLedger

variable (k S : Type u) [CommRing k] [CommRing S] [Algebra k S]

/-- Recover an actual single-ledger conditional solution from a point of the
localized original candidate scheme, keeping its endpoint and value isomorphisms. -/
def finishLocalizedSpecPoint
    (p : specOver (k := k) S ⟶ specOver (k := k) (UnitCandidateRing k)) :
    FinishSingleLedgerUnitFiber S :=
  finishSingleLedgerUnitPoint S k (affineAlgebraPointEquiv (R := k) (UnitCandidateRing k) S p)

/-- Restrict the recovered localization point to the original affine ring. -/
private def finishSpecAffineRestriction (q : UnitCandidateRing k →ₐ[k] S) : CandidateRing k →ₐ[k] S where
  toRingHom := q.toRingHom.comp (algebraMap (CandidateRing k) (UnitCandidateRing k))
  commutes' a := q.commutes a

/-- The two evaluated coordinates and the recovered interpolation parameter
are the three original affine coordinates, and the written operation is `finish₁`. -/
theorem finish_localized_spec_readout
    (p : specOver (k := k) S ⟶ specOver (k := k) (UnitCandidateRing k)) :
    let x := finishLocalizedSpecPoint k S p
    let q := affineAlgebraPointEquiv (R := k) (UnitCandidateRing k) S p
    let a := finishSpecAffineRestriction k S q
    let δ := a (Ideal.Quotient.mk _ (MvPolynomial.X 0))
    let μ := a (Ideal.Quotient.mk _ (MvPolynomial.X 1))
    ((finishSingleLedgerEvaluation S).obj x.fst).as = (δ, μ) ∧
      a (Ideal.Quotient.mk _ (MvPolynomial.X 2)) = 1 ∧
      (∀ z : AmbientBusy S, x.fst.fst.obj.finishOp z = (z.1 + μ * z.2.2, z.2.1 - μ * z.2.2)) := by
  let q := affineAlgebraPointEquiv (R := k) (UnitCandidateRing k) S p
  let a := finishSpecAffineRestriction k S q
  let x := finishLocalizedSpecPoint k S p
  have h : (x.fst.fst.toCandidate S).val = (finishAffinePointEquiv S k a).val := rfl
  obtain ⟨hd, hm, hr⟩ := finishAffinePoint_coordinates S k a
  rw [← h] at hd hm hr
  have repaired := finishSingleLedgerUnit_repaired S x
  refine ⟨Prod.ext hd hm, hr.symm.trans repaired.1, fun z => ?_⟩
  exact (repaired.2.1 z).trans (congrArg
    (fun μ : S => (z.1 + μ * z.2.2, z.2.1 - μ * z.2.2)) hm)

/-- No old-law parameter triple over a nonzero test algebra has the same two
values as this affine solution. This excludes every choice of old `rho`. -/
theorem finish_spec_old_law_rejected [Nontrivial S]
    (p : specOver (k := k) S ⟶ specOver (k := k) (UnitCandidateRing k)) :
    ¬ ∃ c : OldFixedCandidate S,
      (c.val.delta, c.val.mu) =
        ((finishSingleLedgerEvaluation S).obj (finishLocalizedSpecPoint k S p).fst).as := by
  rintro ⟨c, hc⟩
  let x := finishLocalizedSpecPoint k S p
  have h := Discrete.eq_of_hom x.iso.hom
  change ((finishSingleLedgerEvaluation S).obj x.fst).as = x.snd.as.val at h
  have hu := x.snd.as.property
  rw [← h, ← hc] at hu
  letI := oldFixedUnitCandidate_subsingleton S (⟨c,hu⟩ : OldFixedUnitCandidate S)
  exact zero_ne_one (Subsingleton.elim (0 : S) 1)

/-- The older localized scheme has no affine test point over a nonzero algebra. -/
theorem old_fixed_localized_spec_no_point [Nontrivial S] :
    IsEmpty (specOver (k := k) S ⟶ specOver (k := k) (OldFixedUnitRing k)) := by
  constructor
  intro p
  let q := affineAlgebraPointEquiv (R := k) (OldFixedUnitRing k) S p
  letI := oldFixedUnitCandidate_subsingleton S (oldFixedOpenPoints k S q)
  exact zero_ne_one (Subsingleton.elim (0 : S) 1)

/-- The same old scheme is empty on underlying points, but a zero affine
test algebra has a relative morphism from its own empty spectrum. -/
theorem old_fixed_localized_zero_test [Subsingleton S] :
    IsEmpty (Spec (CommRingCat.of (OldFixedUnitRing k))) ∧
      Nonempty (specOver (k := k) S ⟶ specOver (k := k) (OldFixedUnitRing k)) := by
  obtain ⟨q⟩ := oldFixedOpen_zero_test_point k S
  exact ⟨oldFixedUnitScheme_empty k, ⟨(affineAlgebraPointEquiv (R := k) (OldFixedUnitRing k) S).symm q⟩⟩

/-- The repaired rational triple supplies the nonempty affine example. -/
private def rationalUnitCandidate : UnitCandidate ℚ :=
  ⟨⟨⟨1,1,1⟩, (closed_all_words_iff ℚ _).mpr (by simp)⟩, isUnit_one, isUnit_one⟩

/-- The rational point is the relative Spec map of the original localized
candidate point with both evaluation coordinates one. -/
def rationalFinishSpecPoint :
    specOver (k := ℚ) ℚ ⟶ specOver (k := ℚ) (UnitCandidateRing ℚ) :=
  specOverMap ((finishUnitPointEquiv ℚ ℚ).symm rationalUnitCandidate)

/-- Read the original rational repaired solution from the actual Spec map.
The same rational evaluation is rejected by `finish_spec_old_law_rejected`. -/
theorem rational_finish_spec_evaluation :
    ((finishSingleLedgerEvaluation ℚ).obj
      (finishLocalizedSpecPoint ℚ ℚ rationalFinishSpecPoint).fst).as = (1,1) := by
  unfold finishLocalizedSpecPoint rationalFinishSpecPoint
  rw [affineAlgebraPointEquiv_specOverMap]
  change ((finishUnitPointEquiv ℚ ℚ ((finishUnitPointEquiv ℚ ℚ).symm rationalUnitCandidate)).val.val.delta,
    (finishUnitPointEquiv ℚ ℚ ((finishUnitPointEquiv ℚ ℚ).symm rationalUnitCandidate)).val.val.mu) = (1,1)
  rw [(finishUnitPointEquiv ℚ ℚ).apply_symm_apply]
  rfl

end SHIGURE.ConstrainedChanges.PhaseLedger
