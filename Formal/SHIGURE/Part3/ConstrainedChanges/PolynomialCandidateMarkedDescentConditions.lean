import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedCounitConditions
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalAtlasCriteria

/-! # All permitted tests on the descended diagram

## Implementation notes

The affine charts in the proof of Theorem 8.6 must realize the given
fixed coordinates. Once this has been established, Definition 8.5's
invariance transfers the local extra locus to any permitted test.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open IndependentMarkedDiagram
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {U : Scheme.AffineOpenCover.{u,u} T.left}
    (B : FramedNativeAtlas P (affineAtlasCover U)) (law : B.native.Laws)
    (shared : ∀ r : U.I₀, B.Shared r) (marks : ∀ r : U.I₀, B.chartFixedIsos T r)
    (fixed : ∀ f : P.FixedBlock, PolynomialFixedReductCompatible (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
      (P.degree (P.fixedVertex f)).toSheaf (affineAtlasCover U) (B.native.vertex (P.fixedVertex f))
      (originalFixedSource P T f) ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      (fun r => marks r f))
    (common : ∀ (z : P.shape.Vertex) (s : (P.signature z).SortType), IsOriginalSharedSort P z s →
      PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
        (B.native.vertex z) s (Marked.freeModuleSheaf T.left (P.rank z s))
        (freeModuleSheaf_quasiCoherent T.left (P.rank z s)) (B.chartFreeMark (U := U) z s))
    (sections : ∀ p : P.Parameter, ParameterDatumCompatible (affineAtlasCover U)
      (polynomialCarrierDescentData (P.theory (P.parameterVertex p))
        (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf (affineAtlasCover U)
        (B.native.vertex (P.parameterVertex p)) (P.parameterSort p)) (fun r => B.param r p))


variable (decl : OriginalExtraCoordinates P T)

/-- This descent lemma for Theorem 8.6 uses the prescribed equations and units on the chosen
cover.
A family of local semantic conditions gives a valid atlas on the
descended marked object, including the actual prescribed scalar values. -/
theorem counitTest_valid (records : ∀ r, B.prescribedConditions decl r) (r : U.I₀) :
    (B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections).HasOriginalExtrasOn decl
      (B.counitTest (T := T) (U := U) law shared marks fixed common sections r) :=
  (B.counitTest_valid_iff law shared marks fixed common sections decl r).mpr ⟨records r⟩

/-- This extension step in Theorem 8.6 needs the comparison invariance of Definition 8.5.
Every allowed affine presentation of the same descended diagram
satisfies the extra conditions, including on nonflat tests. -/
theorem extra_of_marked_descent (records : ∀ r, B.prescribedConditions decl r)
    (inv : (B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections).OriginalAllowedExtrasInvariant decl)
    {R : Type u} [CommRing R] {q : Spec (.of R) ⟶ T.left}
    (t : (B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections).OriginalAffineTest q)
    (allowed : OriginalAffineTest.Allowed (B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections) t decl) :
    OriginalAffineTest.ExtraConditions (B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections) t :=
  (B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections).originalAffineExtra_of_allowed_atlas
    decl inv U (B.counitTest (T := T) (U := U) law shared marks fixed common sections)
    (B.counitTest_valid law shared marks fixed common sections decl records) t allowed

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
