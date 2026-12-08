import Mathlib.CategoryTheory.SingleObj
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalIndexedNativeHom
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuadraticCoverData

/-! # A nonidentity index in the original marked quadratic diagram -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples PolynomialSupportedTerminals PolynomialCandidateIndexedExecution

private abbrev Index := SingleObj (Equiv.Perm Bool)
private abbrev star : Index := SingleObj.star (Equiv.Perm Bool)
private abbrev index := constantOriginalDiagramIndex quadraticSpec Index

private abbrev chart : IndexedChartObject (P := fun _ : Index => quadraticSpec) integralTest :=
  ⟨star, localCover, originalPairwise⟩

private abbrev charts :=
  ofPairedCharts (P := fun _ : Index => quadraticSpec) (same := fun _ => rfl) integralTest

private abbrev swapIndex : star ⟶ star := Equiv.swap false true

private theorem swapIndex_ne_id : swapIndex ≠ 𝟙 star := by
  intro h
  have values := congrArg (fun f : star ⟶ star => (show Equiv.Perm Bool from f) false) h
  change true = false at values
  cases values

private abbrev identity := Comparison.refl (N := charts) (T := index.theory) chart

private def relabelled : Comparison charts index.theory chart chart where
  index := swapIndex
  whole := identity.whole
  vertex_base := identity.vertex_base

/-- The original nonlinear diagram and all its named module-map marks over the
actual D(2), D(3) cover retain the nonidentity permutation of the index. -/
def originalQuadraticIndexedSwap : NativeMarkedHom index integralTest chart chart :=
  ⟨relabelled, PreservesNamedPins.refl (N := charts) (T := index.theory)
    (marks := originalNamedPins index integralTest) chart⟩

private abbrev homReadout := canonicalIndexedNativeHomEquiv index integralTest chart chart

/-- Extraction and evaluation recover the same whole marked comparison,
including its nonidentity index arrow. -/
theorem originalQuadraticIndexedSwap_roundtrip :
    homReadout (homReadout.symm originalQuadraticIndexedSwap) = originalQuadraticIndexedSwap :=
  homReadout.apply_symm_apply originalQuadraticIndexedSwap

/-- The actual index is still nonidentity after the full marked Hom round trip. -/
theorem originalQuadraticIndexedSwap_readout_nonidentity :
    (homReadout (homReadout.symm originalQuadraticIndexedSwap)).val.index ≠ 𝟙 star := by
  rw [originalQuadraticIndexedSwap_roundtrip]
  exact swapIndex_ne_id

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
