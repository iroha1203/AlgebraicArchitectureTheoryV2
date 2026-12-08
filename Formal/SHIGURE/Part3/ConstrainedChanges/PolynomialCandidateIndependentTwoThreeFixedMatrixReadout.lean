import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointNativeCoverCompatibility
import Formal.SHIGURE.Part2.Families.StructuredOperationDescent

/-! # Actual overlap cancellation and exact D(3) fixed-matrix readout -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL PolynomialCandidateComparisonFrames

attribute [local instance] diagramFixedRelEmpty diagramFixedPartialEmpty

private noncomputable abbrev rightLeg := diagram.chartOverlapRight two three

/-- Pull back the actual fixed isomorphism from D(3) to the literal
geometric overlap, before reading its matrix. -/
noncomputable abbrev rightOverlapFixedIso (f : spec.FixedBlock) :=
  (Scheme.Modules.pullback (rightLeg).hom).mapIso ((diagram.affineFixedMark three f).onSort ())

private theorem normalizedMatrix {R S U : Type u} [CommRing R] [CommRing S] [CommRing U]
    {m : ℕ} (e : R ≃+* S) (g : R →+* U) (G : Matrix.GeneralLinearGroup (Fin m) R) :
    Matrix.GeneralLinearGroup.map (g.comp e.symm.toRingHom) (Matrix.GeneralLinearGroup.map e.toRingHom G) =
      Matrix.GeneralLinearGroup.map g G := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change g (e.symm (e (G i j))) = g (G i j)
  rw [e.symm_apply_apply]

private noncomputable abbrev rightFrameEquiv :=
  framedCarrierIsoEquiv
    (pullFreeFrame (rightLeg).hom (IndependentMarkedDiagram.fixedSourceFrameOn (P := spec) (T := integral) three.map .positive ()))
    (pullFreeFrame (rightLeg).hom (rankFrame (spec.fixedRanks .positive ())
      (three.frame (spec.fixedVertex .positive) ((spec.fixedNames .positive).val.onSort ()))))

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

namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

/-- If two compatible native families agree on the first cover member, their
second arrows agree after pullback to the same overlap test. -/
theorem endpointCompatible_cancelSource {X Y : Scheme.{u}} {S U : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial] [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds U.signature}
    {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X U n e} {a : Interpretation S U}
    (cover : FppfCover X)
    (L K : ∀ i, SheafPolynomialEndpointIso a (A.pullback (cover.f i)) (B.pullback (cover.f i)))
    (l : EndpointNativeCoverCompatible cover L) (k : EndpointNativeCoverCompatible cover K)
    (s : S.signature.SortType) (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) (same : L i = K i) :
    (Scheme.Modules.pullback r).map ((L j).onSort s).hom =
      (Scheme.Modules.pullback r).map ((K j).onSort s).hom := by
  let M := A.str.carrier s
  let c := moduleCompositionIso (cover.f i) p q hp M
  let d := moduleCompositionIso (cover.f j) r q hr M
  let t := c ≪≫ d.symm
  have transition :
      canonicalModuleTransition cover M (A.carrierRank s).1.quasiCoherent q p r hp hr = t.hom :=
    canonicalModuleTransition_eq_composition cover M (A.carrierRank s).1.quasiCoherent q p r hp hr
  have first := l.onSort s q p r hp hr
  have second := k.onSort s q p r hp hr
  rw [same, transition] at first
  rw [transition] at second
  exact (cancel_epi t.hom).mp (first.symm.trans second)

end SHIGURE.PolynomialRealizations
