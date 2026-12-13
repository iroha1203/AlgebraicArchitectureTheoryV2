import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeAffineAtlasCover
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedNativeAtlasReadback
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateParallelOriginalPathLaw

/-! # The two original nonlinear affine pieces, with one actual descent perturbation -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.AtlasExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateNativeDescentGate
open PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open PolynomialRealizations.SheafPolynomialQuadraticExamples

/-- Each case uses the same original nonlinear vertex data. The altered
case changes the actual mixed state map on just one member of the cover. -/
noncomputable def originalData (altered : Bool) : FramedNativeAtlas spec localCover where
  native := if altered then negative else positive
  frame r z s := by
    cases altered <;> exact
      (freeModuleSheafPullbackIso (localMap r) 1).symm ≪≫
        ((Scheme.Modules.pullback (localMap r)).mapIso (Marked.Examples.twoThreeRankOneFreeIso base))
  param _ p := nomatch p
  relation r := by
    cases altered <;> exact namedParallelPaths_of_equal_generators _ rfl

/-- Keep the literal same model and map family on the affine ring presentation. -/
noncomputable def onCharts (altered : Bool) : FramedNativeAtlas spec (affineAtlasCover charts) :=
  charts_cover_eq.symm ▸ originalData altered

/-- Use equality of covers to transfer both success and failure of the Proposition 7.9 mixed descent
laws. -/
private theorem transport_laws {C D : FppfCover base} (same : C = D) (data : FramedNativeAtlas spec C) :
    ((same ▸ data : FramedNativeAtlas spec D).native).Laws ↔ data.native.Laws := by
  cases same
  rfl

/-- The original mixed transitions agree for the original chart data. -/
theorem onCharts_positive_laws : (onCharts false).native.Laws :=
  (transport_laws charts_cover_eq.symm (originalData false)).2 positive_laws

/-- The same original mixed state-square failure applies to the altered
actual chart data, which still obeys its own named path relation on each chart. -/
theorem onCharts_negative_not_laws : ¬ (onCharts true).native.Laws :=
  fun h => negative_not_laws ((transport_laws charts_cover_eq.symm (originalData true)).1 h)

/-- Read the actual original finite chart arrays on D(2) and on D(3). -/
noncomputable def explicitData (altered : Bool) : ExplicitAffineAtlas spec charts :=
  (onCharts altered).toExplicit (fun _ _ s hs => (Set.notMem_empty s hs).elim)

/-- Decoding the actual chart arrays uses the same two original local
models and the same chosen original or perturbed mixed maps. -/
theorem explicitData_native (altered : Bool) : (explicitData altered).nativeDiagram = (onCharts altered).native :=
  (onCharts altered).nativeDiagram_readback _

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.AtlasExample
