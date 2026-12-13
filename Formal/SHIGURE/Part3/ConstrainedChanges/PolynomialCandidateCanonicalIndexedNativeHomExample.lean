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

/-- Test Definition 8.5 on a quadratic diagram with a single translation object and Boolean
permutations as arrows. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Use the sole object of the permutation groupoid as both endpoints of the index swap in the
Definition 8.5 example. -/
private abbrev star : Index := SingleObj.star (Equiv.Perm Bool)
/-- Give every permutation the same quadratic theory action to test whether the indexed Hom in
Theorem 8.6 retains the arrow. -/
private abbrev index := constantOriginalDiagramIndex quadraticSpec Index

/-- Combine the integral cover and its quadratic gluing data at the unique translation object of the
Definition 8.5 example. -/
private abbrev chart : IndexedChartObject (P := fun _ : Index => quadraticSpec) integralTest :=
  ⟨star, localCover, originalPairwise⟩

/-- Read the paired quadratic charts as diagrams of the same shape for the indexed comparison test
in Theorem 8.6. -/
private abbrev charts :=
  ofPairedCharts (P := fun _ : Index => quadraticSpec) (same := fun _ => rfl) integralTest

/-- Choose the transposition of the two Boolean labels to change the index in Definition 8.5 while
fixing the underlying diagram. -/
private abbrev swapIndex : star ⟶ star := Equiv.swap false true

/-- Evaluate the swap at false to distinguish its index from the identity after the Hom round trip
in Theorem 8.6. -/
private theorem swapIndex_ne_id : swapIndex ≠ 𝟙 star := by
  intro h
  have values := congrArg (fun f : star ⟶ star => (show Equiv.Perm Bool from f) false) h
  change true = false at values
  cases values

/-- Take the reflexive chart comparison as the source of the whole isomorphism and vertex equations
in the Definition 8.5 swap example. -/
private abbrev identity := Comparison.refl (N := charts) (T := index.theory) chart

/-- Replace the identity index by the swap, using the constant theory action to retain the vertex
equations of Definition 8.5. -/
private def relabelled : Comparison charts index.theory chart chart where
  index := swapIndex
  whole := identity.whole
  vertex_base := identity.vertex_base

/-- The original nonlinear diagram and all its named module-map marks over the
actual D(2), D(3) cover retain the nonidentity permutation of the index. -/
def originalQuadraticIndexedSwap : NativeMarkedHom index integralTest chart chart :=
  ⟨relabelled, PreservesNamedPins.refl (N := charts) (T := index.theory)
    (marks := originalNamedPins index integralTest) chart⟩

/-- Apply the native Hom equivalence of Theorem 8.6 to the quadratic endomorphisms to test recovery
of the swap index. -/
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
