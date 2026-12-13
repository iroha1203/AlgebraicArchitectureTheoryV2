import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedChange
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramCoefficients

/-! # Comparison of the two indexed coefficient actions -/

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


/-- The native coefficient objects have equal parameters, edges and models.
Read the two coefficient fibers by their original object equation. -/
theorem indexedRead_obj :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    ∀ D, (indexedRead (R := R) L T ⋙ indexedChange L T b).obj D = (indexedSemanticCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b ⋙ indexedRead (R := S) L T).obj D := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
  intro D
  apply ObjectProperty.FullSubcategory.ext
  change object P b ⟨D.1, (L D.1).forget D.2⟩ =
    ⟨D.1, (L D.1).forget (fiberObject (fun i => (L i).compile) b D)⟩
  unfold object
  rw [fiberObject_eq, fiberObject_eq]
  rfl

end SHIGURE.ConstrainedChanges.DiagramLaws
