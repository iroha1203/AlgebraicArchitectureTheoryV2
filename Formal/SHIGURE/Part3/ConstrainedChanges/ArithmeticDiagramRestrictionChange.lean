import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramRestrictionFunctors

/-! # Arbitrary coefficient change and the same supported restriction -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams PolynomialSupportedTerminals MvPolynomial DeclarationContext

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  {T : OriginalDiagramIndex P Q same}
  {U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v)}
  (D : ∀ i, (L i).Restriction (U i)) (A : IndexedContextInput P Q same T U)

variable {S : Type u} [CommRing S] [Algebra k S] (b : R →ₐ[k] S)

/-- The actual native action of a coefficient map commutes with restriction
over each original index and across all index arrows. -/
def restrictNativeChange :
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := R) (fun i => (D i).target) Q same (targetIndex L D A)
    letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := S) (fun i => (D i).target) Q same (targetIndex L D A)
    indexedSemanticCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b ⋙
      restrictNative L D A S ≅
    restrictNative L D A R ⋙
      indexedSemanticCoefficientFunctor (fun i => (D i).target) Q same (targetIndex L D A) b :=
  indexedSemanticContextCoefficientIso (fun i => (L i).compile) Q same (index L T) U
    (fun i => (L i).pathTrees (D i).trees)
    (fun i => (L i).pathClosed (U i) (D i).trees (D i).closed)
    (fun i => (D i).fixedSorts) (fun i => (D i).fixedTotals) (fun i => (D i).fixedQuantities)
    (fun i => (L i).extraSupport (U i) (D i).extra (D i).keep)
    (fun i => (D i).unitSupport) (contextInput L A) b

/-- Arbitrary coefficients commute with substitution on all syntax words. -/
def restrictWordsChange :
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := R) (fun i => (D i).target) Q same (targetIndex L D A)
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := R) (fun i => (D i).target) Q same (targetIndex L D A)
    letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := S) (fun i => (D i).target) Q same (targetIndex L D A)
    letI := indexedCandidateGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := S) (fun i => (D i).target) Q same (targetIndex L D A)
    indexedDiagramSyntaxCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b ⋙
      restrictWords L D A S ≅
    restrictWords L D A R ⋙
      indexedDiagramSyntaxCoefficientFunctor (fun i => (D i).target) Q same (targetIndex L D A) b :=
  indexedSyntaxContextCoefficientIso (fun i => (L i).compile) Q same (index L T) U
    (fun i => (L i).pathTrees (D i).trees)
    (fun i => (L i).pathClosed (U i) (D i).trees (D i).closed)
    (fun i => (D i).fixedSorts) (fun i => (D i).fixedTotals) (fun i => (D i).fixedQuantities)
    (fun i => (L i).extraSupport (U i) (D i).extra (D i).keep)
    (fun i => (D i).unitSupport) (contextInput L A) b

end SHIGURE.ConstrainedChanges.DiagramLaws
