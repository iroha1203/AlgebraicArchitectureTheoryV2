import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitMarkedEvaluation

/-! # Exact extra conditions on the global evaluation

## Implementation notes

First read the additional equations and units on the actual charts of
the global diagram. For other presentations, transport the conditions
using the given invariance in Definition 8.5.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open IndependentMarkedDiagram
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {U : Scheme.AffineOpenCover.{u,u} T.left}
    (D : ExplicitAffineAtlas P U) (overlap : ∀ e s, D.matrixOverlap e s)
    (arrays : ∀ r : U.I₀, D.chartFixedArrays T r)
    (fixed : ∀ f : P.FixedBlock, PolynomialFixedReductCompatible (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
      (P.degree (P.fixedVertex f)).toSheaf (affineAtlasCover U) (D.vertex (P.fixedVertex f))
      (originalFixedSource P T f) ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      (fun r => (D.fixedIdentificationEquiv T r f).symm (arrays r f)))
    (common : ∀ (z : P.shape.Vertex) (s : (P.signature z).SortType), IsOriginalSharedSort P z s →
      PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
        (D.vertex z) s (Marked.freeModuleSheaf T.left (P.rank z s))
        (freeModuleSheaf_quasiCoherent T.left (P.rank z s)) (D.toFramedNative.chartFreeMark (U := U) z s))
    (sections : ∀ p : P.Parameter, ParameterDatumCompatible (affineAtlasCover U)
      (polynomialCarrierDescentData (P.theory (P.parameterVertex p))
        (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf (affineAtlasCover U)
        (D.vertex (P.parameterVertex p)) (P.parameterSort p)) (fun r => (D.core r).parameterOn (D.carrier r) (D.frame r) p))

    (decl : OriginalExtraCoordinates P T)

/-- This criterion for Theorem 8.6 uses the unique inverses of the units in Definition 8.5.
A chart on the evaluated diagram satisfies the prescribed conditions
precisely when the given arrays possess their inverse record. -/
theorem evaluationTest_valid_iff (r : U.I₀) :
    (D.evaluateMarked (T := T) (U := U) overlap arrays fixed common sections).HasOriginalExtrasOn decl
      (D.evaluationTest (T := T) (U := U) overlap arrays fixed common sections r) ↔
        Nonempty (D.prescribedRecord decl r) :=
  (D.toFramedNative.counitTest_valid_iff (T := T) (U := U) (D.matrix_iff_native_laws.mp overlap)
    D.toFramedNative_shared (fun r f => (D.fixedIdentificationEquiv T r f).symm (arrays r f))
    fixed common sections decl r).trans
    (D.prescribedRecordEquiv decl r).symm.nonempty_congr

/-- This existence step in Theorem 8.6 only needs the prescribed records on the given cover.
The local records give an actual valid presentation of the evaluated
independent diagram on the original base. -/
theorem evaluateMarked_hasAtlas (records : ∀ r, D.prescribedRecord decl r) :
    ∃ tests : ∀ r, (D.evaluateMarked (T := T) (U := U) overlap arrays fixed common sections).OriginalAffineTest (U.f r),
      ∀ r, (D.evaluateMarked (T := T) (U := U) overlap arrays fixed common sections).HasOriginalExtrasOn decl (tests r) :=
  ⟨(D.evaluationTest (T := T) (U := U) overlap arrays fixed common sections), fun r =>
    (D.evaluationTest_valid_iff (T := T) (U := U) overlap arrays fixed common sections decl r).mpr ⟨records r⟩⟩

/-- Theorem 8.6 uses the invariance in Definition 8.5 here to pass beyond the given charts.
Extra equations and units hold on every allowed test of the
evaluation whenever the prescribed locus is invariant. -/
theorem evaluateMarked_allTests (records : ∀ r, D.prescribedRecord decl r)
    (inv : (D.evaluateMarked (T := T) (U := U) overlap arrays fixed common sections).OriginalAllowedExtrasInvariant decl)
    {R : Type u} [CommRing R] {q : Spec (.of R) ⟶ T.left}
    (t : (D.evaluateMarked (T := T) (U := U) overlap arrays fixed common sections).OriginalAffineTest q)
    (allowed : OriginalAffineTest.Allowed (D.evaluateMarked (T := T) (U := U) overlap arrays fixed common sections) t decl) :
    OriginalAffineTest.ExtraConditions (D.evaluateMarked (T := T) (U := U) overlap arrays fixed common sections) t :=
  D.toFramedNative.extra_of_marked_descent (T := T) (U := U) (D.matrix_iff_native_laws.mp overlap)
    D.toFramedNative_shared (fun r f => (D.fixedIdentificationEquiv T r f).symm (arrays r f))
    fixed common sections decl
    (fun r => D.prescribedRecordEquiv decl r (records r)) inv t allowed

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas
