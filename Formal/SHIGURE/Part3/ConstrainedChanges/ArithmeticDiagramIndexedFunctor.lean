import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndex
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramNativeRestriction

/-! # Evaluation over the joint groupoid of translations and state comparisons -/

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

/-- The original models satisfying their own vertex tests, independently at
every specified translation. Comparisons use the original theory index. -/
def indexedModels :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    ObjectProperty (IndexedSemanticDiagram P (R := R)) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  exact fun D => (L D.1).Holds D.2

/-- Read the original indexed comparison, including the original index arrow
and all four markings, on the underlying semantic diagrams. -/
def indexedRead :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    IndexedSemanticDiagram (fun i => (L i).compile) (R := R) ⥤ (indexedModels (R := R) L T).FullSubcategory :=
  (T.nativeData (R := R)).readObjects (fun i => (L i).forget)
    (fun D => (L D.1).Holds D.2) (fun D => (L D.1).forget_holds D.2)

/-- Lift every comparison between the independent models with vertex Laws. -/
def indexedReadFullyFaithful :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    (indexedRead (R := R) L T).FullyFaithful :=
  (T.nativeData (R := R)).readObjectsFullyFaithful (fun i => (L i).forget)
    (fun D => (L D.1).Holds D.2) (fun D => (L D.1).forget_holds D.2)

end SHIGURE.ConstrainedChanges.DiagramLaws
