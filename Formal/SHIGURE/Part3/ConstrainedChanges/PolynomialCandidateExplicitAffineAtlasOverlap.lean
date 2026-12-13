import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAffineAtlasExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalModuleMarksMatrixOverlap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFixedMarkFrame

/-! # The actual matrix squares for the decoded original affine atlas -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {X : Scheme.{u}} {U : X.AffineOpenCover} (A : ExplicitAffineAtlas P U)
    (e : P.shape.Edge) (s : (P.signature e.1).SortType)

/-- Take carrier descent data at the generator's input sort for the overlap square in Proposition
7.9. -/
private noncomputable abbrev sourceDatum :=
  polynomialCarrierDescentData (P.theory e.1) (P.rank e.1) (P.degree e.1).toSheaf
    (affineAtlasCover U) (A.vertex e.1) s

/-- Use the generator's sort translation to choose the output carrier descent data for the square in
Proposition 7.9. -/
private noncomputable abbrev targetDatum :=
  polynomialCarrierDescentData (P.theory e.2.1) (P.rank e.2.1) (P.degree e.2.1).toSheaf
    (affineAtlasCover U) (A.vertex e.2.1) ((P.interpretation e).onSort s)

/-- Read the decoded edge at the chosen input sort on each chart for the morphism descent test of
Proposition 7.9. -/
private noncomputable abbrev onSort (r : U.I₀) := (A.edge r e).onSort s

/-- At one original generator and sort, the matrices use the actual two
vertex transitions and the independently decoded rectangular maps, in the
same four pulled frames. -/
def matrixOverlap : Prop :=
  PolynomialModuleMarksMatrixPairwise (affineAtlasCover U) (sourceDatum A e s) (targetDatum A e s)
    (onSort A e s)
    (fun i j => pullFreeFrame (pullback.fst (U.f i) (U.f j)) (A.frame i e.1 s))
    (fun i j => pullFreeFrame (pullback.snd (U.f i) (U.f j)) (A.frame j e.1 s))
    (fun i j => pullFreeFrame (pullback.fst (U.f i) (U.f j)) (A.frame i e.2.1 ((P.interpretation e).onSort s)))
    (fun i j => pullFreeFrame (pullback.snd (U.f i) (U.f j)) (A.frame j e.2.1 ((P.interpretation e).onSort s)))

/-- In the given overlap frames, turn the edge matrix squares into the pairwise compatibility needed
for Proposition 7.9 and conversely. -/
private theorem matrixOverlap_iff_pairwise :
    A.matrixOverlap e s ↔ PolynomialModuleMarksPairwise (affineAtlasCover U)
      (sourceDatum A e s) (targetDatum A e s) (onSort A e s) :=
  polynomialModuleMarksMatrixPairwise_iff (affineAtlasCover U) (sourceDatum A e s) (targetDatum A e s)
    (onSort A e s) _ _ _ _

/-- The original overlap condition in actual matrices is equivalent to the
ordinary transition square on every scheme test, for all rectangular H. -/
theorem matrixOverlap_iff_mixedCompatible :
    (∀ s, A.matrixOverlap e s) ↔ PolynomialMixedCompatible
      (P.equation e.1) (P.equation e.2.1) (P.rank e.1) (P.rank e.2.1)
      (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf (affineAtlasCover U)
      (A.vertex e.1) (A.vertex e.2.1) (P.interpretation e) (fun r => A.edge r e) := by
  constructor
  · intro matrix s Y q i j p r hp hr
    exact polynomialModuleMarks_comm_of_pullbacks (affineAtlasCover U)
      (sourceDatum A e s) (targetDatum A e s) (onSort A e s)
      ((A.matrixOverlap_iff_pairwise e s).mp (matrix s)) q p r hp hr
  · intro mixed s
    apply (A.matrixOverlap_iff_pairwise e s).mpr
    intro i j
    exact mixed s _ _ _ rfl pullback.condition.symm

/-- Only the actual original chart overlap matrices are needed to assemble
the entire named Execution. Its local named relations come from each core. -/
noncomputable def executionOfMatrices (matrix : ∀ e s, A.matrixOverlap e s) :
    P.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics X) :=
  A.execution (fun e => (A.matrixOverlap_iff_mixedCompatible e).mp (matrix e))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas
