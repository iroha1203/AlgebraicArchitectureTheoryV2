import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentNativePullback
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePulledOriginalTest

/-! # Affine tests after changing the base of an independent diagram

## Implementation notes

Compare the two successive pullbacks to the single composite using
the module composition isomorphism. At a shared sort the frame
is determined by the global mark and must agree exactly.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)
    {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ U.left)

/-- Definition 8.5 keeps the declared coordinates and pulls their
values along the given coefficient map of Theorem 8.6. -/
def OriginalExtraCoordinates.pullback (decl : OriginalExtraCoordinates P T) :
    OriginalExtraCoordinates P U where
  labels := decl.labels
  value i := f.left.appTop.hom (decl.value i)

/-- At each original sort use the module composition comparison of
Proposition 7.9 to move test frames in Theorem 8.6. -/
private abbrev baseTestIso (z : P.shape.Vertex) (s : (P.signature z).SortType) :=
  moduleCompositionIso f.left q (q ≫ f.left) rfl ((A.model z).str.carrier s)

/-- A frame on the pulled diagram determines a frame of the
original diagram on the composite test in Theorem 8.6. -/
def compositeTest (t : (A.pullback f).OriginalAffineTest q) :
    A.OriginalAffineTest (q ≫ f.left) where
  frame z s := t.frame z s ≪≫ baseTestIso A f q z s
  shared z s h := by
    rw [t.shared z s h]
    exact pullFreeFrame_composition f.left q rfl (A.sharedFrame z s h)

/-- For arbitrary coefficient change in Theorem 8.6 all original
test frames on the composite arise, including the shared frames. -/
def coefficientTestEquiv :
    (A.pullback f).OriginalAffineTest q ≃ A.OriginalAffineTest (q ≫ f.left) where
  toFun := A.compositeTest f q
  invFun t :=
    { frame := fun z s => t.frame z s ≪≫ (baseTestIso A f q z s).symm
      shared := fun z s h => by
        rw [t.shared z s h, ← pullFreeFrame_composition f.left q rfl (A.sharedFrame z s h)]
        simp only [baseTestIso, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
        rfl }
  left_inv t := by
    apply OriginalAffineTest.ext
    funext z s
    simp only [compositeTest, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  right_inv t := by
    apply OriginalAffineTest.ext
    funext z s
    simp only [compositeTest, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
