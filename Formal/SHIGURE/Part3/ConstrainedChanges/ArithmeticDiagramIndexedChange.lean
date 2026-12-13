import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramCoefficients

/-! # Change of coefficients on the indexed independent models -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same)

open PolynomialIndexedCoefficients
variable (b : R →ₐ[k] S)

/-- Restrict the original action of a coefficient morphism along the vertex
tests. The original comparison acts on every labelled point as before. -/
def indexedChange :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    (indexedModels (R := R) L T).FullSubcategory ⥤
      (indexedModels (R := S) L T).FullSubcategory := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact (indexedModels (R := S) L T).lift
    ((indexedModels (R := R) L T).ι ⋙ indexedSemanticCoefficientFunctor P Q same T b)
    (fun D => by
      change (L D.obj.1).Holds (fiberObject P b D.obj)
      rw [fiberObject_eq]
      exact (L D.obj.1).holds_map b D.obj.2 D.property)

end SHIGURE.ConstrainedChanges.DiagramLaws
