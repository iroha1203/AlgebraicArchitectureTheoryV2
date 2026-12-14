import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialExecutionRecords

/-! # Original polynomial comparison points over the identity theory -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialTotalTerminals

section Row

variable {R : Type u} [CommRing R]

/-- Inclusion of a native polynomial row map keeps its labelled points. -/
theorem polynomialRowInclusion_points (T : PolynomialTheory.{u})
    {A B : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩}
    (h : A ⟶ B) (K : Type u) [CommRing K] [Algebra R K]
    (s : T.obj.signature.SortType) (x : Fin (A.1 s) → K) :
    PolynomialIndexedPoints.map K ((Pseudofunctor.CoGrothendieck.ι
      (polynomialTotalSemantics R) T).map h) ⟨s, x⟩ =
      (⟨s, h.val.app K s x⟩ : PolynomialIndexedPoints.Points K
        (⟨T, B⟩ : TotalCategory (polynomialTotalSemantics R))) := by
  let Y : TotalCategory (polynomialTotalSemantics R) := ⟨T, B⟩
  let f := (Pseudofunctor.CoGrothendieck.ι (polynomialTotalSemantics R) T).map h
  let idY : Pseudofunctor.CoGrothendieck.Hom Y Y := 𝟙 Y
  have state : f.fiber = h ≫ idY.fiber := rfl
  change (⟨s, f.fiber.val.app K s x⟩ : PolynomialIndexedPoints.Points K Y) =
    ⟨s, h.val.app K s x⟩
  rw [state]
  change (⟨s, (h ≫ (show Pseudofunctor.CoGrothendieck.Hom Y Y from 𝟙 Y).fiber).val.app K s x⟩ :
    PolynomialIndexedPoints.Points K Y) = _
  rw [PolynomialIndexedPoints.state_id]
  simp only [PolynomialIndexedPoints.row_comp_apply (R := R) K T,
    PolynomialIndexedPoints.row_eqToHom_apply (R := R) K T, cast_eq]

end Row

section Original

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- Use the absence of relation symbols in the polynomial specification of Definition 8.5 to form
the vertex model category. -/
private local instance executionRelEmpty (v : P.shape.Vertex) :
    IsEmpty (P.theory v).signature.Rel := P.relationEmpty v

/-- Use the total operations of Definition 8.5 to discharge the empty partial signature requirement
for vertex models. -/
private local instance executionPartialEmpty (v : P.shape.Vertex) :
    IsEmpty (P.theory v).signature.Partial := P.partialEmpty v

/-- With relations and partial symbols absent, use the natural model category to compute comparison
maps on points in Theorem 8.6. -/
private local instance executionModelCategory (v : P.shape.Vertex) :
    Category.{u+1,u+1} (NaturalModels R (P.theory v)) :=
  @NaturalModels.instCategory R inferInstance (P.theory v)
    (executionRelEmpty P v) (executionPartialEmpty P v)

/-- Each original comparison still lies over its original identity theory. -/
theorem originalPolynomialVertexComparison_base {D E : SemanticDiagram P R}
    (a : D ⟶ E) (v : P.shape.Vertex) :
    ((polynomialExecutionVertexTotal P v).map a).base = 𝟙 (diagramPolynomialTheory P v) :=
  rfl

/-- Each original comparison point is computed by its original native
linear model isomorphism at that vertex. -/
theorem originalPolynomialVertexComparison_points {D E : SemanticDiagram P R}
    (a : D ⟶ E) (v : P.shape.Vertex)
    (K : Type u) [CommRing K] [Algebra R K]
    (s : (P.signature v).SortType) (x : Fin (P.rank v s) → K) :
    PolynomialIndexedPoints.map K ((polynomialExecutionVertexTotal P v).map a) ⟨s, x⟩ =
      (⟨s, (a.vertexIso v).hom.app K s x⟩ :
        PolynomialIndexedPoints.Points K (diagramTotalModel E v)) :=
  polynomialRowInclusion_points (diagramPolynomialTheory P v)
    (naturalModelCategoryIso (a.vertexIso v)).hom K s x

end Original
end SHIGURE.ConstrainedChanges
end
