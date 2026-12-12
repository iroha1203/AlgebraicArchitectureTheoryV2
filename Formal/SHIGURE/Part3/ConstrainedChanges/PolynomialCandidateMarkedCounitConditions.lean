import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedCounitReadout

/-! # The extra locus survives the descent of the marked diagram

## Implementation notes

Normalize the two actual affine readings by the same Gamma-Spec
isomorphism. The base map fixes the algebra instance. This is enough
to transport the prescribed coordinates and all extra equations.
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

/-- For Theorem 8.6 this lemma passes from global sections to the chart ring by the affine
identification.
Extracting the coefficients on the descended carriers in their
counit frames returns precisely the original local arrays. -/
theorem counitTest_data (r : U.I₀) :
    OriginalAffineTest.readout (B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections)
      (B.counitTest (T := T) (U := U) law shared marks fixed common sections r) =
    PolynomialCandidateFullObject.rawData P (B.model r) (B.edge r) (B.frame r) (B.param r) := by
  letI : Algebra k Γ(Spec (U.X r), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) (U.f r))
  letI : Algebra k (U.X r) := (extraTestScalarMap (T := T) (U.f r)).toAlgebra
  let A := B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections
  let t := B.counitTest (T := T) (U := U) law shared marks fixed common sections r
  refine (A.framedExtraTest_readout t).symm.trans ?_
  rw [B.counitTest_readout law shared marks fixed common sections r]
  exact framedSpec_readout (T := T) (q := U.f r) (B.localTestData r)

/-- This test for Theorem 8.6 uses the fixed coordinates and polynomial conditions of Definition
8.5.
The prescribed conditions before descent agree with the conditions
on the actual original test of the new independent object. -/
theorem counitTest_valid_iff (decl : OriginalExtraCoordinates P T) (r : U.I₀) :
    (B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections).HasOriginalExtrasOn decl
      (B.counitTest (T := T) (U := U) law shared marks fixed common sections r) ↔
      Nonempty (B.prescribedConditions decl r) := by
  unfold HasOriginalExtrasOn OriginalAffineTest.Allowed OriginalAffineTest.ExtraConditions
  rw [B.counitTest_data law shared marks fixed common sections r]
  exact ⟨fun h => ⟨⟨h⟩⟩, fun ⟨h⟩ => h.down⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
