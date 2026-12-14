import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeParameterPin
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDescendedAffineExtraConditions

/-! # The retained parameter and extra conditions on the original affine tests -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

/-- Match vertices by shape equality to check parameters alongside the extra conditions of
Definition 8.5. -/
private abbrev parameterComparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z, Interpretation (P.theory z) (Q.theory ((parameterComparisonQuiver shape).obj z)))
    (α : ∀ z, P.theory z ≅ Q.theory ((parameterComparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (parameterComparisonQuiver shape) e)))

/-- Use the prescribed theory components to keep one whole comparison throughout the affine tests of
Theorem 8.6. -/
private abbrev parameterWholeComparison :=
  PolynomialCandidateGlobalHom.Whole D.localDiagram E.localDiagram (parameterComparisonQuiver shape)
    D.originalPointLocalLaws E.originalPointLocalLaws
    (polynomialCandidateTargetRelations_of_commonShape shape E.localDiagram E.originalPointLocalLaws) α

variable (W : parameterWholeComparison D E shape α)
    (ranks : ∀ z s, Q.rank ((parameterComparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)
    (p : P.Parameter) (p' : Q.Parameter)

local notation "sourceVertex" => P.parameterVertex p
local notation "sourceSort" => P.parameterSort p
local notation "targetVertex" => wholeParameterTargetVertex (P := P) (Q := Q) shape p

/-- Read the global comparison at the parameter vertex alongside the extra conditions of Definition
8.5. -/
private abbrev wholeParameterEndpoint :=
  D.originalWholeEndpoint E shape a α ha W sourceVertex

/-- Use matching ranks to realize the recovered GL alongside the affine equations and unit data of
Theorem 8.6. -/
private abbrev chartParameterEndpoint (r : cover.I₀) :=
  D.chartVertexEndpoint E r sourceVertex targetVertex (a sourceVertex) (ranks sourceVertex)
    (D.originalWholeChartGL E shape a α ha W ranks sourceVertex r)

variable {Y : Scheme.{u}} [IsAffine Y] (r : cover.I₀) (f : Y ⟶ cover.X r)

include q in
/-- On the same whole comparison, read the retained-parameter condition
from its original chart GL and recover both objects' original extra
equations, unit values and inverses on the given actual affine test. -/
theorem originalWholeParameter_and_affineExtra
    (nameEq : comparedParameterPosition (P := P) (Q := Q) p targetVertex (a sourceVertex) =
      parameterPosition Q p') :
    (D.originalDescendedParameter p ≫
        ((wholeParameterEndpoint D E shape a α ha W p).onSort sourceSort).hom =
      E.originalParameterNamedTarget p' (comparedParameterPosition (P := P) (Q := Q) p targetVertex (a sourceVertex)) nameEq ↔
      ∀ l : cover.I₀,
        D.parameter p l ≫
            ((chartParameterEndpoint D E shape a α ha W ranks p l).onSort sourceSort).hom =
          E.originalParameterNamedLocalTarget p' (comparedParameterPosition (P := P) (Q := Q) p targetVertex (a sourceVertex)) nameEq l) ∧
    D.affineTestExtraConditions r f ∧ E.affineTestExtraConditions r f :=
  ⟨D.originalWholeParameterComparison_iff_chart E shape a α ha q W ranks p p' nameEq,
    D.affineTestExtraConditions_hold r f, E.affineTestExtraConditions_hold r f⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
