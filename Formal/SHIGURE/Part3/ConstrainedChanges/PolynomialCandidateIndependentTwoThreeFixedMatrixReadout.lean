import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointNativeCoverCancellation

/-! # Actual overlap cancellation and exact D(3) fixed-matrix readout -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL PolynomialCandidateComparisonFrames

attribute [local instance] diagramFixedRelEmpty diagramFixedPartialEmpty

/-- Choose the projection from the common overlap to D(3) to test the right restriction of a fixed
mark in Proposition 7.9. -/
private noncomputable abbrev rightLeg := diagram.chartOverlapRight two three

/-- Pull back the actual fixed isomorphism from D(3) to the literal
geometric overlap, before reading its matrix. -/
noncomputable abbrev rightOverlapFixedIso (f : spec.FixedBlock) :=
  (Scheme.Modules.pullback (rightLeg).hom).mapIso ((diagram.affineFixedMark three f).onSort ())

/-- Cancel a ring isomorphism and its inverse entrywise to read the original GL matrix under
coefficient change in Theorem 8.6. -/
private theorem normalizedMatrix {R S U : Type u} [CommRing R] [CommRing S] [CommRing U]
    {m : ℕ} (e : R ≃+* S) (g : R →+* U) (G : Matrix.GeneralLinearGroup (Fin m) R) :
    Matrix.GeneralLinearGroup.map (g.comp e.symm.toRingHom) (Matrix.GeneralLinearGroup.map e.toRingHom G) =
      Matrix.GeneralLinearGroup.map g G := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change g (e.symm (e (G i j))) = g (G i j)
  rw [e.symm_apply_apply]

/-- Pull the D(3) source and target frames to the overlap to compare both signed identifications of
Definition 8.5 in one basis. -/
private noncomputable abbrev rightFrameEquiv :=
  framedCarrierIsoEquiv
    (pullFreeFrame (rightLeg).hom (IndependentMarkedDiagram.fixedSourceFrameOn (P := spec) (T := integral) three.map .positive ()))
    (pullFreeFrame (rightLeg).hom (rankFrame (spec.fixedRanks .positive ())
      (three.frame (spec.fixedVertex .positive) ((spec.fixedNames .positive).val.onSort ()))))

/-- Use compatibility of matrix extraction with pullback to detect distinct fixed maps on the D(3)
side of the overlap in Theorem 8.6. -/
private theorem rightMatrix_from_iso (f : spec.FixedBlock) :
    rightMatrix f = rightFrameEquiv (rightOverlapFixedIso f) := by
  let a := IndependentMarkedDiagram.fixedSourceFrameOn (P := spec) (T := integral) three.map f ()
  let b := rankFrame (spec.fixedRanks f ()) (three.frame (spec.fixedVertex f) ((spec.fixedNames f).val.onSort ()))
  let g := (rightLeg).hom
  let c := (diagram.affineFixedMark three f).onSort ()
  let e := (Scheme.ΓSpecIso three.ring).commRingCatIsoToRingEquiv
  have read : rightMatrix f = Matrix.GeneralLinearGroup.map (g.appTop.hom.comp e.symm.toRingHom)
      (Matrix.GeneralLinearGroup.map e.toRingHom (framedCarrierIsoEquiv a b c)) :=
    congrArg (Matrix.GeneralLinearGroup.map (diagram.chartLegCoefficients rightLeg))
      (diagram.affineFixedIdentificationMatrices_sectionGL three f ())
  exact read.trans ((normalizedMatrix e g.appTop.hom _).trans
    (framedCarrierIsoEquiv_pullback a b g c).symm)

/-- Equality of the actual D(3) isomorphisms yields equality of their
complete original right-hand matrix readings on D(2) × D(3). -/
theorem rightMatrix_eq_of_overlapIso_eq
    (same : rightOverlapFixedIso .positive = rightOverlapFixedIso .negative) :
    rightMatrix .positive = rightMatrix .negative :=
  (rightMatrix_from_iso .positive).trans ((congrArg rightFrameEquiv same).trans (rightMatrix_from_iso .negative).symm)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
