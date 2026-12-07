import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCandidateBaseChange
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramRuleTransport

/-! # The original candidate chart and its actual coefficient functor

The chart's coefficient action is identified with the existing original
candidate and independent-semantic coefficient functors. All raw entries
are preserved literally; unit inverse equality follows from the same
original unit equation. No naturality or endpoint equality is supplied.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialCandidateBaseChange

open CategoryTheory MvPolynomial PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (P : PolynomialDiagramSpec k)

/-- Every original primitive, edge and parameter coordinate is acted on by
the same algebra homomorphism as the completed candidate coefficient API. -/
theorem ringPointCandidateEquiv_data_natural (f : R →ₐ[k] S)
    (g : P.chart.CoordinateRing →ₐ[k] R) :
    (P.ringPointCandidateEquiv (f.comp g)).data =
      (P.ringPointCandidateEquiv g).data.mapCoefficients f := rfl

/-- Arbitrary coefficient change commutes with the whole original candidate
recovery, including the unique inverse for every original unit condition. -/
theorem ringPointCandidateEquiv_natural (f : R →ₐ[k] S)
    (g : P.chart.CoordinateRing →ₐ[k] R) :
    P.ringPointCandidateEquiv (f.comp g) = (P.ringPointCandidateEquiv g).mapCoefficients f := by
  let c := P.ringPointCandidateEquiv (f.comp g)
  let d := (P.ringPointCandidateEquiv g).mapCoefficients f
  have data : c.data = d.data := ringPointCandidateEquiv_data_natural P f g
  apply CandidateDiagram.eq_of_data_inverse_eq data
  funext i
  have left := c.unitEquation i
  change c.unitInverse i * aeval c.data.coordinates (P.unitValue i) = 1 at left
  rw [data] at left
  have unit : IsUnit (aeval d.data.coordinates (P.unitValue i)) :=
    isUnit_iff_exists_inv'.mpr ⟨d.unitInverse i,d.unitEquation i⟩
  exact unit.mul_right_cancel (left.trans (d.unitEquation i).symm)

/-- The original independent-semantic coefficient functor is exactly the
one induced by the same ring point; no chosen replacement model occurs. -/
theorem ringPointSemanticEquiv_natural (f : R →ₐ[k] S)
    (g : P.chart.CoordinateRing →ₐ[k] R) :
    (semanticDiagramCoefficientFunctor (P := P) f).obj (P.ringPointSemanticEquiv g) =
      P.ringPointSemanticEquiv (f.comp g) := by
  change ((P.ringPointCandidateEquiv g).toSemantic.toCandidate.mapCoefficients f).toSemantic =
    (P.ringPointCandidateEquiv (f.comp g)).toSemantic
  rw [CandidateDiagram.toSemantic_toCandidate, ringPointCandidateEquiv_natural]

/-- Every original vertex model agrees with its independently specified
all-algebra scalar extension, using the completed coefficient API. -/
theorem ringPointSemanticEquiv_models_natural (f : R →ₐ[k] S)
    (g : P.chart.CoordinateRing →ₐ[k] R) (v : P.shape.Vertex) :
    (P.ringPointSemanticEquiv (f.comp g)).models v =
      ((P.ringPointSemanticEquiv g).models v).baseChange f.toRingHom := by
  rw [← ringPointSemanticEquiv_natural P f g]
  exact semanticDiagramCoefficientFunctor_models f _ v

/-- Every original native edge retains the same independently specified
natural map under arbitrary coefficient change. -/
theorem ringPointSemanticEquiv_edges_natural (f : R →ₐ[k] S)
    (g : P.chart.CoordinateRing →ₐ[k] R) (e : P.shape.Edge) :
    ((P.ringPointSemanticEquiv (f.comp g)).edge e).val =
      ((P.ringPointSemanticEquiv g).edge e).val.semanticBaseChange f.toRingHom := by
  rw [← ringPointSemanticEquiv_natural P f g]
  exact semanticDiagramCoefficientFunctor_edges f _ e

end SHIGURE.ConstrainedChanges.FinitePolynomialCandidateBaseChange
