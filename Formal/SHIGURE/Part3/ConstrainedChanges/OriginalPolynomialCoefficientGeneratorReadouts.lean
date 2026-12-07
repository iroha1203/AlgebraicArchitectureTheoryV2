import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialExecutionRecords
import Mathlib.CategoryTheory.PathCategory.MorphismProperty

section

/-! # Coefficient change on the original polynomial Execution diagram -/

universe u v hv c hc
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalCoefficientDiagrams
variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (P : PolynomialDiagramSpec k) (b : R →ₐ[k] S)

open PolynomialIndexedCoefficients PolynomialIndexedOriginalDiagrams

/-- The comparison at each original vertex is its existing native
coefficient vertex identification. -/
def originalPolynomialCoefficientVertex (D : SemanticDiagram P R)
    (v : P.shape.Vertex) :
    (originalPolynomialExecutionDiagram P ((semanticDiagramCoefficientFunctor b).obj D)).obj
        ((CategoryTheory.Quotient.functor P.shape.NamedRelation).obj v) ≅
      ((originalPolynomialExecutionDiagram P D) ⋙ totalFunctor b.toRingHom).obj
        ((CategoryTheory.Quotient.functor P.shape.NamedRelation).obj v) :=
  eqToIso (original_vertex P P.shape rfl b D v)

end OriginalCoefficientDiagrams
end SHIGURE.ConstrainedChanges
end

end

section

/-! # The actual coefficient-changed Execution generator -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalCoefficientDiagrams
variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (P : PolynomialDiagramSpec k) (b : R →ₐ[k] S)

open PolynomialIndexedCoefficients PolynomialIndexedOriginalDiagrams

/-- Read the coefficient-changed generator at the two actual source
Execution vertices, before forming any comparison square. -/
theorem originalPolynomialCoefficientChangedGenerator_readout (D : SemanticDiagram P R)
    {v w : P.shape.Vertex} (e : v ⟶ w) :
    let F := originalPolynomialExecutionDiagram P ((semanticDiagramCoefficientFunctor b).obj D)
    let Q := CategoryTheory.Quotient.functor P.shape.NamedRelation
    (show F.obj (Q.obj v) ⟶ F.obj (Q.obj w) from
      edgeAtShape P P.shape rfl ((semanticDiagramCoefficientFunctor b).obj D) ⟨v, w, e⟩) =
        F.map (Q.map e.toPath) :=
  (originalPolynomialExecutionGenerator_edgeAtShape P
    ((semanticDiagramCoefficientFunctor b).obj D) ⟨v, w, e⟩).symm

end OriginalCoefficientDiagrams
end SHIGURE.ConstrainedChanges
end

end

section

/-! # The original Execution generator after postcomposition -/

universe u a ha b hb c hc
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

/-- Postcomposing an original generator readout is congruence of a single
map on a fixed Hom, before any coefficient or polynomial model is present. -/
private theorem mapGeneratorReadout {A : Type a} [Category.{ha} A]
    {B : Type b} [Category.{hb} B] {C : Type c} [Category.{hc} C]
    (F : A ⥤ B) (G : B ⥤ C) {v w : A} (e : v ⟶ w)
    {f : F.obj v ⟶ F.obj w} (readout : f = F.map e) :
    G.map f = (F ⋙ G).map e :=
  congrArg (fun g : F.obj v ⟶ F.obj w => G.map g) readout

section OriginalCoefficientDiagrams
variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (P : PolynomialDiagramSpec k) (b : R →ₐ[k] S)

open PolynomialIndexedCoefficients PolynomialIndexedOriginalDiagrams

/-- The scalar functor on the original raw generator is its map in the
postcomposed Execution diagram, on the same original endpoints. -/
theorem originalPolynomialCoefficientMappedGenerator_readout (D : SemanticDiagram P R)
    {v w : P.shape.Vertex} (e : v ⟶ w) :
    let F := originalPolynomialExecutionDiagram P D
    let G := totalFunctor b.toRingHom
    let Q := CategoryTheory.Quotient.functor P.shape.NamedRelation
    G.map (edgeAtShape P P.shape rfl D ⟨v, w, e⟩) =
      (F ⋙ G).map (Q.map e.toPath) :=
  mapGeneratorReadout (originalPolynomialExecutionDiagram P D) (totalFunctor b.toRingHom)
    ((CategoryTheory.Quotient.functor P.shape.NamedRelation).map e.toPath)
    (originalPolynomialExecutionGenerator_edgeAtShape P D ⟨v, w, e⟩).symm

end OriginalCoefficientDiagrams
end SHIGURE.ConstrainedChanges
end

end
