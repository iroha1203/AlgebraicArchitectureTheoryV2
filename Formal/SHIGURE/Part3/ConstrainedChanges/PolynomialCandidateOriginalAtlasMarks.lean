import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFramedAtlas
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedIdentificationCharts

/-! # Recovering the fixed identifications and sections on the original atlas

## Implementation notes

Definition 8.5 permits several fixed names at one vertex. Each source has
its prescribed frame, while the target uses the atlas frame that reads
the primitive operations. Replacing the latter by the image of each source
frame would lose the relative positions of the different identifications.
The retained sections use that same atlas and its actual scalar entries.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- Theorem 8.6, step 3. On any affine atlas the prescribed fixed model
and the local vertex classify the full preserving matrices for one name
using the rank correspondence of Definition 8.5. -/
def ExplicitAffineAtlas.fixedIdentificationEquiv (T : Over (Spec (.of k)))
    {U : Scheme.AffineOpenCover.{u,u} T.left} (D : ExplicitAffineAtlas P U)
    (r : U.I₀) (f : P.FixedBlock) :=
  PolynomialCandidateChartEndpoints.basisEquiv (R := U.X r)
    (S := (P.fixedSignature f).emptyTheory) (T := P.theory (P.fixedVertex f))
    (m := P.fixedRank f) (n := P.rank (P.fixedVertex f))
    (PolynomialCandidateOriginalFixed.degree (P.fixedData f)) (P.degree (P.fixedVertex f))
    ((originalFixedSource P T f).pullback (U.f r)) ((D.vertex (P.fixedVertex f)).obj r)
    (fun s => pullFreeFrame (U.f r) (originalFixedFrame (P := P) (T := T) f s))
    (D.frame r (P.fixedVertex f))
    ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f))) (P.fixedRanks f)

namespace IndependentMarkedDiagram

variable {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r)) (r : U.I₀)

/-- Theorem 8.6, step 3. Decoding each independent fixed matrix family
in the atlas of the given tests recovers the entire original endpoint
isomorphism, including its inverse and primitive preservation. -/
theorem originalExplicitAtlas_fixedMark (f : P.FixedBlock) :
    let c := OriginalAffineTest.toFramedAffineChart A (tests r)
    (ExplicitAffineAtlas.fixedIdentificationEquiv T (A.originalExplicitAtlas law U tests) r f).symm
      (A.affineFixedIdentificationMatrices c f) = A.affineFixedMark c f :=
  A.affineFixedIdentification_recovers (OriginalAffineTest.toFramedAffineChart A (tests r)) f

/-- Theorem 8.6, step 3. The retained coordinate entries of the same
atlas recover the pulled section of the independent diagram. -/
theorem originalExplicitAtlas_parameter (p : P.Parameter) :
    let D := A.originalExplicitAtlas law U tests
    (D.core r).parameterOn (D.carrier r) (D.frame r) p =
      A.affineParameter (OriginalAffineTest.toFramedAffineChart A (tests r)) p := by
  let D := A.originalExplicitAtlas law U tests
  refine (D.core r).parameterOn_recovers_section (D.carrier r) (D.frame r) p
    (A.affineParameter (OriginalAffineTest.toFramedAffineChart A (tests r)) p) ?_
  intro i
  exact congrArg (fun d : P.RawData (U.X r) => d.parameters p i)
    (A.originalExplicitAtlas_data law U tests r)

end IndependentMarkedDiagram
end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
