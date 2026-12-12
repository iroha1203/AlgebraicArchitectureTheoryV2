import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartQuote

/-! # Recover all the entries of an arbitrary marked chart

## Implementation notes

Boundedness is required when reading a general word. For a
quoted chart it follows from the original finite coefficient ranges.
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

/-- Theorem 8.6. A bounded vertex word evaluates to its entire
natural operation on all algebras, with no discarded coefficients. -/
theorem chartData_vertex (w : ChartWords P R) (h : ChartBounded P w) (v : P.shape.Vertex) :
    (chartData P w).vertex v = (chartValues P w (.inl v)).toNatural :=
  congrArg (fun V : {V : CoefficientStructure R (P.signature v) (P.rank v) //
    V.HasDegreeBounds (P.degree v)} => V.val.toNatural)
    ((boundedCoefficientStructureEquiv (P.degree v)).apply_symm_apply
      ⟨chartValues P w (.inl v), h v⟩)

/-- Theorem 8.6. Reading the quoted words recovers the entire
original array, including rectangular maps and parameter columns. -/
theorem chartQuote_data : chartData P (chartQuote P C t) = C.data := by
  apply PolynomialDiagramSpec.RawData.ext
  · funext v i
    have recovery := (boundedPrimitivePolynomialEquiv (P.degree v)).left_inv
      (C.data.coefficients v)
    rcases i with ⟨f, j, ν⟩ | ⟨q, j, ν⟩
    · change coeff ν.val ((chartValues P (chartQuote P C t) (.inl v)).total f j) = _
      rw [chartQuote_vertex]
      exact (boundedPrimitivePolynomialEquiv_symm_total (P.degree v)
        (boundedPrimitivePolynomialEquiv (P.degree v) (C.data.coefficients v)) f j ν).symm.trans
          (congrFun recovery (.inl ⟨f, j, ν⟩))
    · change coeff ν.val ((chartValues P (chartQuote P C t) (.inl v)).quantity q j) = _
      rw [chartQuote_vertex]
      exact (boundedPrimitivePolynomialEquiv_symm_quantity (P.degree v)
        (boundedPrimitivePolynomialEquiv (P.degree v) (C.data.coefficients v)) q j ν).symm.trans
          (congrFun recovery (.inr ⟨q, j, ν⟩))
  · funext e s i j
    exact scalarWord_eval P (C.data.matrices e s i j)
  · funext p j
    exact scalarWord_eval P (C.data.parameters p j)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
