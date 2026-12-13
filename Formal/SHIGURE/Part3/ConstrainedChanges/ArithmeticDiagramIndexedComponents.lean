import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramVertexReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedObject
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedVertex
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedComparisonHEq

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

/-- The two coefficient actions keep the same original index arrow. -/
theorem indexedRead_index :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    ∀ {X Y : IndexedSemanticDiagram (fun i => (L i).compile) (R := R)} (a : X ⟶ Y),
      HEq ((indexedRead (R := R) L T ⋙ indexedChange L T b).map a).hom.index
        ((indexedSemanticCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b ⋙ indexedRead (R := S) L T).map a).hom.index := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
  intro X Y a
  rfl

/-- The original coefficient map on the restricted comparison reads the
image of its vertex arrow under the total coefficient functor. -/
theorem indexedRead_first :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    ∀ {X Y : IndexedSemanticDiagram (fun i => (L i).compile) (R := R)} (a : X ⟶ Y) (v : Q.Vertex),
      HEq (((indexedRead (R := R) L T ⋙ indexedChange L T b).map a).hom.vertexIso v).hom
        ((totalFunctor b.toRingHom).map (((indexedRead L T).map a).hom.vertexIso v).hom) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
  intro X Y a v
  exact (change_vertex T b ((indexedRead L T).map a).hom v)

/-- Reading the vertex before or after restricting the original graph
has the same image under the total coefficient functor. -/
theorem indexedRead_middle :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    ∀ {X Y : IndexedSemanticDiagram (fun i => (L i).compile) (R := R)} (a : X ⟶ Y) (v : Q.Vertex),
      HEq ((totalFunctor b.toRingHom).map (((indexedRead L T).map a).hom.vertexIso v).hom)
        ((totalFunctor b.toRingHom).map (a.vertexIso v).hom) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
  intro X Y a v
  exact (T.nativeData (R := R)).readObjects_vertex (fun i => (L i).forget)
    (totalFunctor b.toRingHom) (fun D => (L D.1).Holds D.2)
    (fun D => (L D.1).forget_holds D.2) a v

/-- The compiled coefficient map followed by restriction has the same
vertex arrow as the total coefficient functor, up to its endpoint equations. -/
theorem indexedRead_second :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    ∀ {X Y : IndexedSemanticDiagram (fun i => (L i).compile) (R := R)} (a : X ⟶ Y) (v : Q.Vertex),
      HEq ((totalFunctor b.toRingHom).map (a.vertexIso v).hom)
        (((indexedSemanticCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b ⋙ indexedRead (R := S) L T).map a).hom.vertexIso v).hom := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
  intro X Y a v
  exact (change_vertex (index L T) b a v).symm

end SHIGURE.ConstrainedChanges.DiagramLaws
