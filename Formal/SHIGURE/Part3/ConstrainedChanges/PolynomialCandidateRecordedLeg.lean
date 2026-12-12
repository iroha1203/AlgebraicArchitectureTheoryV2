import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateValidLeg
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAtlasInverseEntry

/-! # The actual affine legs of an arbitrary multiple overlap

## Implementation notes

The scheme of an overlap need not be affine. Test by any
affine map into it, specified by compatible legs to the charts.
No common global basis is chosen.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u}
    {P : I → PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (decl : ∀ i, OriginalExtraCoordinates (P i) T) (i : I) (X : RecordedCandidate decl i)
local notation "C" => Sigma.fst X
local notation "A" => Subtype.val (MarkedAffineCandidate.evaluate C)

variable {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ T.left)

/-- Theorem 8.6. At a point of a multiple overlap, keep the
original frame of the specified chart and its prescribed values. -/
def recordedLeg
    (r : (C).U.I₀) (g : Spec (.of R) ⟶ Spec ((C).U.X r)) (h : g ≫ (C).U.f r = q) :
    {d : (A).OriginalAffineTest q // (A).HasOriginalExtrasOn (decl i) d} :=
  validLeg (R := (C).U.X r) (S' := R) (q := (C).U.f r)
    (a := (C).recordedTests r) A (decl i) q g h ((C).recordedTests_valid (decl i) X.2 r)

/-- Theorem 8.6. Every witness on this leg agrees entrywise with
the original array of Definition 8.5 after scalar extension. -/
theorem recordedLeg_inverse
    (r : (C).U.I₀) (g : Spec (.of R) ⟶ Spec ((C).U.X r)) (h : g ≫ (C).U.f r = q)
    (j : (P i).UnitName) :
    letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
    ∀ w : OriginalAffineTest.ExtraWitness A (recordedLeg decl i X q r g h).val,
      w.inverse j = chartEntryMap g (recordedInverse decl i X r j) :=
  validLeg_inverse (R := (C).U.X r) (S' := R) (q := (C).U.f r)
    (a := (C).recordedTests r) A (decl i) q g h ((C).recordedTests_valid (decl i) X.2 r) j _
    (recordedTest_inverse_leg decl i X r g j)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
