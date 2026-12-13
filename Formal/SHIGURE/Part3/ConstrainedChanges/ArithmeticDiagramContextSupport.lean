import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticCoefficientSupport
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts

/-! # Compiled Laws in a supported context of Theorem 8.6 -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialSupportedTerminals MvPolynomial DeclarationContext

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} (L : DiagramLaws P)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))

/-- Adding coefficient equations does not change which primitive,
matrix and parameter coordinates are retained. -/
theorem retained_iff (c : P.Coordinate) :
    c ∈ retainedDiagramCoordinates L.compile U ↔ c ∈ retainedDiagramCoordinates P U := by
  rcases c with ⟨v, ⟨f, r⟩ | ⟨q, r⟩⟩ | (⟨e, s, i, j⟩ | ⟨p, i⟩) <;> exact Iff.rfl

/-- The actual path recursion uses precisely the same representative
at every edge of the compiled diagram. -/
theorem stored {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    storedPathInterpretation L.compile p = storedPathInterpretation P p := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    cases p with
    | nil => rfl
    | cons q d =>
      change (P.interpretation ⟨b,c,e⟩).comp (storedPathInterpretation L.compile (.cons q d)) =
        (P.interpretation ⟨b,c,e⟩).comp (storedPathInterpretation P (.cons q d))
      rw [ih]

/-- The extra support input for the existing diagram restriction is
derived for every added equation. Only the old extra conditions need
their original variable supports as inputs. -/
theorem extraSupport
    (original : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    (keep : ∀ v i, ArithmeticSupport.names (P := diagramPresentation P v) (L.law v i) ⊆
      (U v).declarations) (i : L.compile.EquationName) :
    (↑(L.compile.extraEquation i).vars : Set L.compile.Coordinate) ⊆
      retainedDiagramCoordinates L.compile U := by
  intro c hc
  apply (L.retained_iff U c).mpr
  rcases i with i | ⟨v, p, h⟩
  · exact original i hc
  · exact L.generator_support U v (keep v) p h hc

end SHIGURE.ConstrainedChanges.DiagramLaws
