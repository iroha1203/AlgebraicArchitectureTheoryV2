import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexWord

/-! # The original scalar and vertex inputs to a marked assembly

## Implementation notes

Read the actual finite arithmetic expressions before applying
the fixed, shared and inverse constraints.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open MvPolynomial

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (P : PolynomialDiagramSpec k)

variable (C : ExplicitChartCore P R) (t : P.UnitName → R)

/-- Definition 8.5. The typed words for every entry of the
core chart and its additional inverse variables. -/
def chartQuote : ChartWords P R
  | .inl v => vertexWord P C v
  | .inr (.inl ⟨e, s, i, j⟩) => scalarWord P (C.data.matrices e s i j)
  | .inr (.inr (.inl ⟨p, j⟩)) => scalarWord P (C.data.parameters p j)
  | .inr (.inr (.inr i)) => scalarWord P (t i)

/-- Theorem 8.6. The generated vertex evaluates to the original
full polynomial structure at that vertex. -/
theorem chartQuote_vertex (v : P.shape.Vertex) :
    chartValues P (chartQuote P C t) (.inl v) = (C.data.vertex v).coefficients :=
  vertexWord_eval P C v

/-- Theorem 8.6. All original bounds hold before truncation. -/
theorem chartQuote_bounded : ChartBounded P (chartQuote P C t) := by
  intro v
  rw [chartQuote_vertex]
  exact C.data.vertex_bounds v

/-- Definition 8.5. The inverse variables of this assembly are
the exact scalars supplied at the inverse positions. -/
theorem chartQuote_inverse : chartInverses P (chartQuote P C t) = t :=
  funext (fun i => scalarWord_eval P (t i))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
