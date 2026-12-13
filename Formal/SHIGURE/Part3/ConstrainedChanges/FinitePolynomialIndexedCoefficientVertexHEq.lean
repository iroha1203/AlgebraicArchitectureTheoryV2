import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedCoefficientVertexComposition

/-! # Transport of the original native vertex maps under coefficient laws -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams PolynomialIndexedNativeComparisons PolynomialTotalTerminals

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k U]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- Read a vertex in the common shape of Definition 8.5 so coefficient equalities on diagrams
transport the endpoints of its comparison map. -/
private def vertexObject (v : Q.Vertex) (D : IndexedSemanticDiagram P (R := U)) :
    TotalCategory (polynomialTotalSemantics U) :=
  totalAtShape (P D.1) Q (same D.1) D.2 v

/-- The staged and direct maps at each original vertex agree across
the original object equalities. -/
theorem coefficientVertex_comp_heq (b : R →ₐ[k] S) (c : S →ₐ[k] U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (γ : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E)
    (v : Q.Vertex) :
    HEq (vertexIso P Q same T c (comparison P Q same T b γ) v).hom
      (vertexIso P Q same T (c.comp b) γ v).hom :=
  (conj_eqToHom_iff_heq
    (vertexIso P Q same T c (comparison P Q same T b γ) v).hom
    (vertexIso P Q same T (c.comp b) γ v).hom
    (congrArg (vertexObject P Q same v) (object_comp P b c D))
    (congrArg (vertexObject P Q same v) (object_comp P b c E))).1
    (coefficientVertex_comp_readout P Q same T b c γ v)

/-- The unit map at each original vertex agrees with the original map
across the original object equalities. -/
theorem coefficientVertex_id_heq
    {D E : IndexedSemanticDiagram P (R := U)}
    (γ : Comparison T.theory.toTheoryIndex (T.nativeData (R := U)) D E)
    (v : Q.Vertex) :
    HEq (vertexIso P Q same T (AlgHom.id k U) γ v).hom (γ.vertexIso v).hom :=
  (conj_eqToHom_iff_heq
    (vertexIso P Q same T (AlgHom.id k U) γ v).hom (γ.vertexIso v).hom
    (congrArg (vertexObject P Q same v) (object_id P D))
    (congrArg (vertexObject P Q same v) (object_id P E))).1
    (coefficientVertex_id_readout P Q same T γ v)

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
