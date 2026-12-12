import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent

/-! # Attaching global marks to a descended native diagram

## Implementation notes

For Theorem 8.6 the marks have to land in the carriers of the very
same vertex objects as the mixed maps. This intermediate construction
keeps their global values abstract until all three descent arguments
are available.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {V : FppfCover.{u,u} T.left}
    (D : PolynomialCandidateLocalDiagram P V) (law : D.Laws)
    (fix : ∀ f : P.FixedBlock,
      SheafPolynomialEndpointIso ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
        (originalFixedSource P T f) (D.descendedModel (P.fixedVertex f)))
    (frame : ∀ z s, IsOriginalSharedSort P z s →
      (Marked.freeModuleSheaf T.left (P.rank z s) ≅ (D.descendedModel z).str.carrier s))
    (comm : ∀ e : P.shape.Edge, ∀ s (hs : s ∈ P.sharedSorts e),
      (frame e.1 s (isOriginalSharedSource P e s hs)).hom ≫ (D.descendedChange law e).onSort s =
        (rankFrame (P.sharedRanks e s hs)
          (frame e.2.1 ((P.interpretation e).onSort s) (isOriginalSharedTarget P e s hs))).hom)
    (param : ∀ p : P.Parameter, Marked.freeModuleSheaf T.left 1 ⟶
      (D.descendedModel (P.parameterVertex p)).str.carrier (P.parameterSort p))

/-- Add the marks on the effective carriers before specializing their
descent proofs to the given affine frame families. -/
def attachMarks : IndependentMarkedDiagram P T where
  model := D.descendedModel
  edge := D.descendedChange law
  fixedMark := fix
  sharedFrame := frame
  sharedComm := comm
  parameter := param

/-- The original relations hold on the global diagram for every such marking. -/
theorem attachMarks_relations :
    (attachMarks (T := T) D law fix frame comm param).OriginalRelations :=
  D.descendedPaths_respectsRelations law

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
