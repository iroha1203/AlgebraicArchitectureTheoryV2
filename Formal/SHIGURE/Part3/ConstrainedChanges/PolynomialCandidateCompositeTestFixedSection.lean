import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFixedTestSection

/-! # Fixed section matrices along a composite test

## Implementation notes

Compose both frames with the same carrier comparison before
taking their ratio. This preserves each fixed name separately.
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

variable {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ U.left)
    (t : (A.pullback f).OriginalAffineTest q)

/-- The fixed identification of Definition 8.5 on the changed
base has the same GL as on the corresponding composite test. -/
theorem compositeTest_fixedSection :
    (A.pullback f).testFixedSection b s t = A.testFixedSection b s (A.compositeTest f q t) := by
  let p := A.fixedNameFrame b s
  let u := t.frame (P.fixedVertex b) ((P.fixedNames b).val.onSort s)
  let c := moduleCompositionIso f.left q (q ≫ f.left) rfl
    ((A.model (P.fixedVertex b)).str.carrier ((P.fixedNames b).val.onSort s))
  unfold testFixedSection
  rw [A.fixedNameFrame_pullback f b s, ← pullFreeFrame_composition f.left q rfl p]
  apply congrArg (freeSheafAutomorphismMulEquiv (Spec (.of R)) (P.fixedRank b s))
  change pullFreeFrame q (pullFreeFrame f.left p) ≪≫ (rankFrame (P.fixedRanks b s) u).symm =
    (pullFreeFrame q (pullFreeFrame f.left p) ≪≫ c) ≪≫
      (rankFrame (P.fixedRanks b s) (u ≪≫ c)).symm
  apply Iso.ext
  simp only [rankFrame, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Category.assoc, Iso.hom_inv_id_assoc]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
