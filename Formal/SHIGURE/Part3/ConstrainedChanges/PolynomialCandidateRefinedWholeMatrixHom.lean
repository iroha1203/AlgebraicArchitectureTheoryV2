import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedEndpointMatrix
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedWholeHom
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartGeneratorSquare

/-! # Literal matrices of all whole comparisons on the common refinement

## Implementation notes

Use the double-overlap products at each original vertex and the rectangular
products at each original generator. The same compatible GL arrays evaluate
through whole descent on the original quotient Execution.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateCommonRefinement PolynomialCandidateRefinedEndpointGL
open PolynomialCandidateComparisonFrames

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {C E : FppfCover.{u,u} T.left}
    (D : RawPairwiseGL P T C) (F : RawPairwiseGL Q T E)
    (shape : P.shape = Q.shape)

/-- Use the given shape equality to pair generators in the Theorem 8.6 rectangular matrix equations.
-/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)))
    (ranks : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)

local notation "R" => PolynomialCandidateCommonRefinement.cover C E
local notation "source" => refinedSourceFrame (E := E) D
local notation "target" => refinedTargetFrame (C := C) F shape a ranks

/-- Use the matched ranks and projected frames for the Theorem 8.6 comparison at one vertex and
chart. -/
private abbrev localGL (z : P.shape.Vertex) (r : (R).I₀) :=
  ChartGL (D.globalModel z) (F.globalModel ((comparisonQuiver shape).obj z)) (a z) R (source z) (target z) r

/-- Impose the Theorem 8.6 double overlap products on all chart matrices for one matched vertex. -/
private abbrev vertexMatrixGL (z : P.shape.Vertex) :=
  {G : ∀ r, localGL D F shape a ranks z r //
    MatrixCompatible R (D.globalModel z) (F.globalModel ((comparisonQuiver shape).obj z)) (a z)
      (source z) (target z) G}

/-- Use the two frames to exchange matrix products for module squares on the same Theorem 8.6
family. -/
private def vertexMatrixEquiv (z : P.shape.Vertex) :
    vertexMatrixGL D F shape a ranks z ≃ RefinedVertexGL D F shape a ranks z :=
  Equiv.subtypeEquiv (Equiv.refl _) (matrixCompatible_iff R
    (D.globalModel z) (F.globalModel ((comparisonQuiver shape).obj z)) (a z) (source z) (target z))

section Generator

/-- Restrict the lawful descended source edge to a common chart for the Theorem 8.6 generator
product. -/
private abbrev sourceChange (e : P.shape.Edge) (r : (R).I₀) :
    SheafPolynomialChange (P.interpretation e)
      ((D.globalModel e.1).pullback ((R).f r)) ((D.globalModel e.2.1).pullback ((R).f r)) :=
  (D.localDiagram.descendedChange D.originalPointLocalLaws e).pullback ((R).f r)

/-- Use the shape equality to select the edge interpreted on the target side of the Definition 8.5
square. -/
private abbrev targetEdge (e : P.shape.Edge) := PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e

/-- Pull the matched lawful target edge to the same chart for the second Theorem 8.6 generator
product. -/
private abbrev targetChange (e : P.shape.Edge) (r : (R).I₀) :
    SheafPolynomialChange (Q.interpretation (targetEdge shape e))
      ((F.globalModel ((comparisonQuiver shape).obj e.1)).pullback ((R).f r))
      ((F.globalModel ((comparisonQuiver shape).obj e.2.1)).pullback ((R).f r)) :=
  (F.localDiagram.descendedChange F.originalPointLocalLaws (targetEdge shape e)).pullback ((R).f r)

/-- The literal rectangular products for the two original mixed generators,
read on the same common chart with the sort transport of the theory square. -/
def refinedGeneratorMatrixSquare
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (targetEdge shape e)))
    (rank : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)
    (e : P.shape.Edge) (r : (R).I₀)
    (G : localGL D F shape a rank e.1 r) (H : localGL D F shape a rank e.2.1 r) : Prop :=
  chartGeneratorMatrixSquare (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
    (sourceChange (E := E) D e r) (targetChange (C := C) F shape e r) (q e)
    (source e.1 r) (source e.2.1 r)
    (refinedTargetFrame (C := C) F shape a rank e.1 r) (refinedTargetFrame (C := C) F shape a rank e.2.1 r)
    G.matrices H.matrices

/-- Reflection on this chart gives the original mixed sheaf generator square. -/
theorem refinedGeneratorMatrixSquare_iff (e : P.shape.Edge) (r : (R).I₀)
    (G : localGL D F shape a ranks e.1 r) (H : localGL D F shape a ranks e.2.1 r) :
    refinedGeneratorMatrixSquare D F shape a α ha q ranks e r G H ↔
      SheafPolynomialRawComparisonSquare (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
        (sourceChange (E := E) D e r) (targetChange (C := C) F shape e r) (q e) (G.evaluate, H.evaluate) :=
  chartGeneratorMatrixSquare_iff (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
    (sourceChange (E := E) D e r) (targetChange (C := C) F shape e r) (q e)
    (source e.1 r) (source e.2.1 r) (target e.1 r) (target e.2.1 r) G.matrices H.matrices
    G.evaluate H.evaluate G.evaluate_onSort H.evaluate_onSort

end Generator

/-- The full comparison stores the original local GL arrays and their
literal overlap products and rectangular generator equations. -/
abbrev RefinedWholeMatrixGL
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (targetEdge shape e)))
    (rank : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s) :=
  {G : ∀ z, vertexMatrixGL D F shape a rank z //
    ∀ (e : P.shape.Edge) (r : (R).I₀),
      refinedGeneratorMatrixSquare D F shape a α ha q rank e r ((G e.1).val r) ((G e.2.1).val r)}

/-- Forget only the coordinate presentation of the original overlap and generator equations. -/
def wholeMatrixEquiv :
    RefinedWholeMatrixGL D F shape a α ha q ranks ≃ RefinedWholeGL D F shape a α ha q ranks := by
  refine Equiv.subtypeEquiv (Equiv.piCongrRight (vertexMatrixEquiv D F shape a ranks)) ?_
  intro G
  apply forall_congr'
  intro e
  apply forall_congr'
  intro r
  exact refinedGeneratorMatrixSquare_iff D F shape a α ha q ranks e r ((G e.1).val r) ((G e.2.1).val r)

/-- Every compatible family of literal matrices on the common
refinement evaluates to exactly one original whole execution comparison.
Reading any native comparison gives all its original local GLs again. -/
def refinedWholeMatrixHomEquiv :
    RefinedWholeMatrixGL D F shape a α ha q ranks ≃
      PolynomialCandidateGlobalHom.Whole D.localDiagram F.localDiagram (comparisonQuiver shape)
        D.originalPointLocalLaws F.originalPointLocalLaws
        (polynomialCandidateTargetRelations_of_commonShape shape F.localDiagram F.originalPointLocalLaws) α :=
  (wholeMatrixEquiv D F shape a α ha q ranks).trans (refinedWholeHomEquiv D F shape a α ha q ranks)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
