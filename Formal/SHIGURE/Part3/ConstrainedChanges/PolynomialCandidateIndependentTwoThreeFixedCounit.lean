import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverFixedCounit
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeExecutionRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExample

/-! # Effectivity consumes the literal D(2) and D(3) original named fixed matrices -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise PolynomialCandidateComparisonFrames
open SheafPolynomialTwoThreeDescentExamples

attribute [local instance] diagramFixedRelEmpty diagramFixedPartialEmpty

/-- Read the fixed block's inclusion from its declared names for the two-chart endpoint test of
Definition 8.5. -/
private abbrev inclusion (f : spec.FixedBlock) :=
  (spec.fixedNames f).val.toInterpretation (T := spec.theory (spec.fixedVertex f))

/-- Use the prescribed integral fixed source as the common model whose restrictions enter the two
local identifications of Definition 8.5. -/
private abbrev fixedModel (f : spec.FixedBlock) := originalFixedSource spec integral f

/-- Type the global endpoint isomorphism over the given fixed inclusion to compare the two descent
constructions of Theorem 8.6. -/
private abbrev Mark (f : spec.FixedBlock) :=
  SheafPolynomialEndpointIso (inclusion f) (fixedModel f) (diagram.model (spec.fixedVertex f))

/-- Decode the literal signed basis matrices separately on the two actual
localization charts, before giving a proof of any overlap compatibility. -/
noncomputable def twoThreeFixedLocal (f : spec.FixedBlock) (r : Fin 2) :
    SheafPolynomialEndpointIso (inclusion f) ((fixedModel f).pullback (localMap r))
      ((diagram.model (spec.fixedVertex f)).pullback (localMap r)) :=
  Fin.cases ((diagram.affineFixedIdentificationEquiv two f).symm (diagram.affineFixedIdentificationMatrices two f))
    (fun i => Fin.cases ((diagram.affineFixedIdentificationEquiv three f).symm
      (diagram.affineFixedIdentificationMatrices three f)) (fun j => Fin.elim0 j) i) r

/-- Decode each of the two chart matrices to identify its endpoint with the restriction of the
original mark in Theorem 8.6. -/
private theorem twoThreeFixedLocal_recovers (f : spec.FixedBlock) (r : Fin 2) :
    twoThreeFixedLocal f r = (diagram.fixedMark f).pullback (localMap r) := by
  fin_cases r
  · exact diagram.affineFixedIdentification_recovers two f
  · exact diagram.affineFixedIdentification_recovers three f

/-- The actual fppf input contains the full decoded records from the two
literal localization rings, with their native original overlap condition. -/
noncomputable def twoThreeFixedDatum (f : spec.FixedBlock) :
    ActualCoverEndpoint (inclusion f) localCover (fixedModel f) (diagram.model (spec.fixedVertex f)) :=
  ⟨twoThreeFixedLocal f, endpointNativeCoverCompatible_of_readout localCover (twoThreeFixedLocal f)
    (diagram.fixedMark f) (fun r => (twoThreeFixedLocal_recovers f r).symm)⟩

/-- Use the empty family of named relations to apply the whole execution counit in the two-chart
example of Theorem 8.6. -/
private theorem lawful : diagram.OriginalRelations := fun r => nomatch r

/-- For a lawful diagram on an fppf cover, identify the execution counit's component with the model
counit used for fixed marks in Theorem 8.6. -/
private theorem wholeCounit_at {k : Type} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (B : IndependentMarkedDiagram P T) (U : FppfCover T.left)
    (h : B.OriginalRelations) (z : P.shape.Vertex) :
    (B.actualHomAtlas_executionIso U h).app ((Quotient.functor P.shape.NamedRelation).obj z) =
      boundedNativeCounit (U := polynomialCandidateVertexTheory P z) (B.actualHomAtlas_modelIso U z) :=
  B.actualHomAtlas_pathsIso_app U h z

/-- On this exact D(2)/D(3) cover, the marked vertex component is the
same C2 counit used by the original whole Execution isomorphism. -/
theorem twoThreeWholeCounit_at_fixed (f : spec.FixedBlock) :
    type_of% (wholeCounit_at diagram localCover lawful (spec.fixedVertex f)) :=
  wholeCounit_at diagram localCover lawful (spec.fixedVertex f)

/-- Effective fixed descent and the same original C2 counit consume the
proper mark from these two actual charts, separately for either name. -/
noncomputable def twoThreeFixedThroughCounit (f : spec.FixedBlock) : Mark f :=
  SheafPolynomialEndpointIso.conjugateByModelIso (Iso.refl (fixedModel f))
    (diagram.actualHomAtlas_modelIso localCover (spec.fixedVertex f)).symm
    (descentFixedOnCover (spec.equation (spec.fixedVertex f)) (spec.rank (spec.fixedVertex f))
      (spec.degree (spec.fixedVertex f)).toSheaf localCover (fixedModel f) (diagram.model (spec.fixedVertex f))
      (inclusion f) (twoThreeFixedDatum f))

/-- The two actual effective restrictions recover exactly the given
local fixed endpoints at D(2) and D(3). -/
theorem twoThreeFixedThroughCounit_recovers (f : spec.FixedBlock) (r : Fin 2) :
    (twoThreeFixedThroughCounit f).pullback (localMap r) = twoThreeFixedLocal f r :=
  fixedCounitOnCover_recovers (spec.equation (spec.fixedVertex f)) (spec.rank (spec.fixedVertex f))
    (spec.degree (spec.fixedVertex f)).toSheaf localCover (fixedModel f) (diagram.model (spec.fixedVertex f))
    (inclusion f) (twoThreeFixedDatum f) r

/-- The fixed endpoint reconstructed on the actual cover is the original whole fixed endpoint. -/
theorem twoThreeFixedThroughCounit_eq (f : spec.FixedBlock) :
    twoThreeFixedThroughCounit f = diagram.fixedMark f := by
  apply (actualCoverEndpointEquiv (inclusion f) localCover).injective
  apply Subtype.ext
  funext r
  exact (twoThreeFixedThroughCounit_recovers f r).trans (twoThreeFixedLocal_recovers f r)

/-- The exact full forward and inverse matrices read back through the
C2 counit on the original D(2) chart. -/
theorem twoThreeFixedThroughCounit_two (f : spec.FixedBlock) :
    diagram.affineFixedIdentificationEquiv two f ((twoThreeFixedThroughCounit f).pullback two.map) =
      diagram.affineFixedIdentificationMatrices two f := by
  let e := diagram.affineFixedIdentificationEquiv two f
  have recovery : (twoThreeFixedThroughCounit f).pullback two.map =
      e.symm (diagram.affineFixedIdentificationMatrices two f) := twoThreeFixedThroughCounit_recovers f 0
  exact (congrArg e recovery).trans (e.apply_symm_apply _)

/-- The corresponding full matrix readback is on the actual D(3) chart. -/
theorem twoThreeFixedThroughCounit_three (f : spec.FixedBlock) :
    diagram.affineFixedIdentificationEquiv three f ((twoThreeFixedThroughCounit f).pullback three.map) =
      diagram.affineFixedIdentificationMatrices three f := by
  let e := diagram.affineFixedIdentificationEquiv three f
  have recovery : (twoThreeFixedThroughCounit f).pullback three.map =
      e.symm (diagram.affineFixedIdentificationMatrices three f) := twoThreeFixedThroughCounit_recovers f 1
  exact (congrArg e recovery).trans (e.apply_symm_apply _)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
