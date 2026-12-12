import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartWords

/-! # Generation from the actual local array and inverse variables

## Implementation notes

The polynomial trees only take individual coefficients as
parameters. The final inputs for a marked chart keep the fixed
identifications separate from the ambient operations.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open MvPolynomial

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (P : PolynomialDiagramSpec k)

/-- Definition 8.5. One scalar leaf is a defined expression. -/
def scalarWord (x : R) :
    RuleCandidate (wholeDiagramRules P R) (some (.inr PUnit.unit)) :=
  ⟨diagramScalarQuote P x, x, diagramScalarQuote_evaluates P x⟩

/-- Definition 8.5. Read the actual ring value of this leaf. -/
theorem scalarWord_eval (x : R) : (scalarWord P x).eval = x :=
  (RuleCandidate.eval_eq_iff _ _).mpr (diagramScalarQuote_evaluates P x)

variable (C : ExplicitChartCore P R)

/-- Theorem 8.6. Use the original arithmetic grammar to quote
the full vertex, including all operations and quantities. -/
def vertexWord (v : P.shape.Vertex) :
    RuleCandidate (wholeDiagramRules P R) (diagramAssemblyType P (.inl v)) := by
  let V := (C.data.vertex v).coefficients
  refine ⟨diagramVertexQuote P v V, V, diagramVertexQuote_evaluates P v V
    (C.data.vertex_bounds v) ?_⟩
  simpa only [V, NaturalStructure.toNatural_coefficients] using C.law v

/-- Theorem 8.6. Generation recovers the full polynomial record. -/
theorem vertexWord_eval (v : P.shape.Vertex) :
    (vertexWord P C v).eval = (C.data.vertex v).coefficients := by
  apply (RuleCandidate.eval_eq_iff _ _).mpr
  apply diagramVertexQuote_evaluates
  · exact C.data.vertex_bounds v
  · simpa only [NaturalStructure.toNatural_coefficients] using C.law v

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
