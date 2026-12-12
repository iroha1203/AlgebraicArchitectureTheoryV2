import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFixedSectionSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartEntryMap

/-! # Entries of fixed matrices over the original chart rings

## Implementation notes

Normalize sections on both affine charts. This is the same
ring map used for the original scalar and inverse coordinates.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateComparisonFrames
open PolynomialCandidatePointPairwise.RawPairwiseGL RealizationFamilies.Quotient

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)
    (b : P.FixedBlock) (s : (P.fixedSignature b).SortType)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- Read the matrix of Definition 8.5 at a given fixed name using
the chart ring, with its original ambient frame. -/
def testFixedMatrix {R : Type u} [CommRing R] {p : Spec (.of R) ⟶ T.left}
    (t : A.OriginalAffineTest p) : Matrix.GeneralLinearGroup (Fin (P.fixedRank b s)) R :=
  (A.affineFixedIdentificationMatrices (OriginalAffineTest.toFramedAffineChart A t) b).matrices s

/-- Identify the matrix extracted in Theorem 8.6 with its
normalized section matrix, including its inverse. -/
theorem testFixedMatrix_eq {R : Type u} [CommRing R] {p : Spec (.of R) ⟶ T.left}
    (t : A.OriginalAffineTest p) :
    A.testFixedMatrix b s t =
      Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
        (A.testFixedSection b s t) := by
  rw [A.testFixedSection_eq]
  exact A.affineFixedIdentificationMatrices_sectionGL _ b s

/-- In Theorem 8.6 the original fixed matrix follows exactly the
same ring homomorphism as all the other chart coordinates. -/
theorem coefficientSquareTest_fixedMatrix {R S : Type u} [CommRing R] [CommRing S]
    (q : Spec (.of R) ⟶ U.left) (p : Spec (.of S) ⟶ T.left)
    (g : Spec (.of R) ⟶ Spec (.of S)) (w : g ≫ p = q ≫ f.left) (t : A.OriginalAffineTest p) :
    (A.pullback f).testFixedMatrix b s (A.coefficientSquareTest f q p g w t) =
      Matrix.GeneralLinearGroup.map (chartEntryMap g) (A.testFixedMatrix b s t) := by
  rw [testFixedMatrix_eq, testFixedMatrix_eq, coefficientSquareTest_fixedSection]
  let e := (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv
  let l := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  let x := A.testFixedSection b s t i j
  change l (g.appTop.hom x) = l (g.appTop.hom (e.symm (e x)))
  rw [e.symm_apply_apply]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
