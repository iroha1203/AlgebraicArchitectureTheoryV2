import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramContextSupport

/-! # Original path trees on the coefficient presentation

## Implementation notes

A comparison in Definition 8.5 carries derivations whose leaves determine
support. Transport along the path equalities preserves those leaves.
Choosing new derivations from existence would lose that guarantee.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialSupportedTerminals MvPolynomial DeclarationContext

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} (L : DiagramLaws P)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))

open CategoryTheory SemanticChanges.SetTheory

section

variable {A B : PrimitivePresentation.{u}}
  {I J I' J' : Interpretation A.theory B.theory}

/-- Transport the original two derivations by equality of the underlying terms. -/
def moveTree (h : I' = I) (e : J' = J) (w : ComparisonWitness I J) :
    ComparisonWitness I' J' := h.symm ▸ e.symm ▸ w

/-- Transport by equality does not change the declaration test of any leaf. -/
theorem moveTree_supported (h : I' = I) (e : J' = J) (w : ComparisonWitness I J)
    (C : DeclarationContext A) (D : DeclarationContext B) :
    ComparisonSupported (moveTree h e w) C D ↔ ComparisonSupported w C D := by
  subst I' J'
  rfl

end

/-- At every path the interpreted primitive representatives are equal, including
their original totality derivations. -/
theorem representative {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    diagramInterpretation (storedPathInterpretation L.compile p) =
      diagramInterpretation (storedPathInterpretation P p) := by
  rw [L.stored p]
  rfl

/-- Reuse every unit, composition and authored identification tree on the
compiled presentation. No default choice of derivations is made. -/
def pathTrees (t : DiagramPathTrees P) : DiagramPathTrees L.compile where
  unit v := t.unit v
  composition p q := moveTree (L.representative (p ≫ q))
    (congrArg₂ Interpretation.comp (L.representative q) (L.representative p)) (t.composition p q)
  identification r := moveTree (L.representative (P.shape.left r))
    (L.representative (P.shape.right r)) (t.identification r)

/-- The original closure proof implies closure for these very same path trees. -/
theorem pathClosed (t : DiagramPathTrees P)
    (h : (diagramPathChoices P t).Closed U) :
    (diagramPathChoices L.compile (L.pathTrees t)).Closed U where
  representative p := by
    change RepresentativeSupported (diagramInterpretation (storedPathInterpretation L.compile p)) _ _
    rw [L.representative]
    exact h.representative p
  unit v := h.unit v
  composition p q := (moveTree_supported (L.representative (p ≫ q))
    (congrArg₂ Interpretation.comp (L.representative q) (L.representative p))
    (t.composition p q) _ _).mpr (h.composition p q)
  identificationLeft r := by
    change RepresentativeSupported (diagramInterpretation
      (storedPathInterpretation L.compile (P.shape.left r))) _ _
    rw [L.representative]
    exact h.identificationLeft r
  identificationRight r := by
    change RepresentativeSupported (diagramInterpretation
      (storedPathInterpretation L.compile (P.shape.right r))) _ _
    rw [L.representative]
    exact h.identificationRight r
  identification r := (moveTree_supported (L.representative (P.shape.left r))
    (L.representative (P.shape.right r)) (t.identification r) _ _).mpr (h.identification r)

end SHIGURE.ConstrainedChanges.DiagramLaws
