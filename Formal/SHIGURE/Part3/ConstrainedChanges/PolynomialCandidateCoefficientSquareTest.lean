import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompositeTestConditions
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedAtlasCriterion

/-! # Reading the same test on a square of affine charts

## Implementation notes

Keep the original chart map after refining an inverse image. This
determines the new frame and an explicit formula for all its entries.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)
    {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ U.left)
    {S : Type u} [CommRing S] (p : Spec (.of S) ⟶ T.left)
    (g : Spec (.of R) ⟶ Spec (.of S)) (w : g ≫ p = q ≫ f.left) (t : A.OriginalAffineTest p)

/-- Theorem 8.6 restricts the original frames to a chart of the
new base using the actual commutative square of the refinement. -/
def coefficientSquareTest : (A.pullback f).OriginalAffineTest q :=
  (A.coefficientTestEquiv f q).symm (w ▸ A.pulledOriginalTest t g)

/-- The inverse law of the test equivalence in Theorem 8.6 identifies
the new frame with the original one restricted along the chart leg. -/
private theorem squareTest_composite :
    A.compositeTest f q (A.coefficientSquareTest f q p g w t) =
      (w ▸ A.pulledOriginalTest t g) :=
  (A.coefficientTestEquiv f q).apply_symm_apply _

/-- Transport the two conditions of Definition 8.5 along equality of
the base maps in the refinement square of Theorem 8.6. -/
private theorem transportValid (decl : OriginalExtraCoordinates P T)
    {x y : Spec (.of R) ⟶ T.left} (e : x = y) (b : A.OriginalAffineTest x)
    (h : A.HasOriginalExtrasOn decl b) :
    A.HasOriginalExtrasOn decl (e ▸ b : A.OriginalAffineTest y) := by
  cases e
  exact h

/-- The original chart equations and inverse existence of Definition
8.5 hold on this precise test over the new base. -/
theorem coefficientSquareTest_valid (decl : OriginalExtraCoordinates P T)
    (valid : A.HasOriginalExtrasOn decl t) :
    (A.pullback f).HasOriginalExtrasOn (decl.pullback f) (A.coefficientSquareTest f q p g w t) := by
  rw [A.compositeTest_valid_iff, A.squareTest_composite]
  exact A.transportValid decl w (A.pulledOriginalTest t g)
    ⟨A.pulledOriginalTest_allowed decl t g valid.1, A.pulledOriginalTest_extra t g valid.2⟩

/-- The actual scalar arrays on the new chart of Theorem 8.6 are
those of the original test restricted along the original chart leg. -/
theorem coefficientSquareTest_data :
    OriginalAffineTest.readout (A.pullback f) (A.coefficientSquareTest f q p g w t) =
      OriginalAffineTest.readout A (A.pulledOriginalTest t g) := by
  rw [A.compositeTest_data, A.squareTest_composite]
  exact Eq.rec (motive := fun l h => OriginalAffineTest.readout A
    (h ▸ A.pulledOriginalTest t g : A.OriginalAffineTest l) =
    OriginalAffineTest.readout A (A.pulledOriginalTest t g)) rfl w

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
