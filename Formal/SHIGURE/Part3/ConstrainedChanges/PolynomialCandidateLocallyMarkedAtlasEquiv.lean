import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedAtlasExtraEquiv
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalAtlasMarks
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompatibleFramedAtlasEquiv

/-! # Fixed identifications and the extra locus on the framed chart equivalence

## Implementation notes

Step 3 of Theorem 8.6 treats the fixed identifications independently
for each name. The base equivalence preserves the vertex transition
data and tests mixed overlap. The dependent fibers below retain the
fixed isomorphisms and extra locus locally on each member. Compatibility
of the marks across charts is a separate descent condition.
-/

universe u v w
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {U : Scheme.AffineOpenCover.{u,u} T.left}
    (fixed : IndependentMarkedDiagram.OriginalExtraCoordinates P T)

/-- The fixed coefficient type is the codomain of the existing GL classifier. -/
private abbrev matrixType {A : Type v} {B : Type w} (_ : A ≃ B) := B

/-- Each fixed block has its own primitive-preserving invertible matrices
between the prescribed source and the common ambient chart frame. -/
abbrev ExplicitAffineAtlas.chartFixedArrays (T : Over (Spec (.of k)))
    {U : Scheme.AffineOpenCover.{u,u} T.left} (D : ExplicitAffineAtlas P U) (r : U.I₀) :=
  ∀ f, matrixType (D.fixedIdentificationEquiv T r f)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- The semantic side uses the actual local endpoint isomorphisms. -/
abbrev FramedNativeAtlas.chartFixedIsos (T : Over (Spec (.of k)))
    {U : Scheme.AffineOpenCover.{u,u} T.left}
    (D : FramedNativeAtlas P (affineAtlasCover U)) (r : U.I₀) :=
  ∀ f : P.FixedBlock, SheafPolynomialEndpointIso
    ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
    ((PolynomialCandidatePointPairwise.originalFixedSource P T f).pullback (U.f r)) (D.model r (P.fixedVertex f))

/-- Recover all fixed names and evaluate the extra locus in the very
same coefficients used for the mixed overlap. -/
def ExplicitAffineAtlas.chartMarksEquiv (D : ExplicitAffineAtlas P U) (r : U.I₀) :
    D.chartFixedArrays T r × D.prescribedRecord fixed r ≃
      D.toFramedNative.chartFixedIsos T r × D.toFramedNative.prescribedConditions fixed r :=
  Equiv.prodCongr (Equiv.piCongrRight fun f => (D.fixedIdentificationEquiv T r f).symm)
    (D.prescribedRecordEquiv fixed r)

/-- The mutually inverse object constructions keep all the local marks,
the C2 transitions and the mixed overlap equations on the whole cover. -/
def locallyMarkedAtlasEquiv (U : Scheme.AffineOpenCover.{u,u} T.left) :
    (Σ D : {D : ExplicitAffineAtlas P U // ∀ e s, D.matrixOverlap e s},
      ∀ r, D.val.chartFixedArrays T r × D.val.prescribedRecord fixed r) ≃
    (Σ B : {D : {D : FramedNativeAtlas P (affineAtlasCover U) // ∀ r, D.Shared r} // D.val.native.Laws},
      ∀ r, B.val.val.chartFixedIsos T r × B.val.val.prescribedConditions fixed r) :=
  Equiv.sigmaCongr (compatibleFramedAtlasEquiv P U) fun D =>
    Equiv.piCongrRight fun r => D.val.chartMarksEquiv fixed r

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
