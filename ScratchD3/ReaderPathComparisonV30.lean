import ScratchD3.ReaderHostV27

/-! # Direct original semantic polynomial path comparison

At the actual lawful SemanticDiagram input, the ordinary path functor uses
main's original total model and original total change as its literal data.
Its equality to the accepted raw reader is proved from the same original
objects and generators. All original relation/Execution results remain those
of that reader. The comparison is built on the literal owning objects first,
then returned to the same original path-reader API by the generated equality.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The original actual semantic models and all ordinary native H are the
literal object/map data of this same free-path construction. No model,
completed functor, relation certificate or invertibility restriction is input. -/
private def semanticPolynomialPathDiagram (D : SemanticDiagram P R) :
    Paths P.shape.Vertex ⥤ TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R) :=
  Paths.lift {
    obj := PolynomialTotalTerminals.diagramTotalModel D
    map e := PolynomialTotalTerminals.diagramTotalChange D ⟨_, _, e⟩ }

/-- Each actual semantic generator is main's same original total arrow. -/
private theorem semanticPolynomialPathDiagram_generator (D : SemanticDiagram P R) (e : P.shape.Edge) :
    (semanticPolynomialPathDiagram P D).map e.2.2.toPath =
      PolynomialTotalTerminals.diagramTotalChange D e :=
  Paths.lift_toPath _ _

/-- The two path factories have the same original quiver data. Prefunctor
has only object/map fields and no functor-Law proofs, so this equality is
checked before Paths.lift introduces any path recursion or categorical Laws. -/
private theorem semanticPolynomialGeneratorData_original (D : SemanticDiagram P R) :
    ({ obj := PolynomialTotalTerminals.diagramTotalModel D
       map := fun {_ _} e => PolynomialTotalTerminals.diagramTotalChange D ⟨_, _, e⟩ } :
      P.shape.Vertex ⥤q TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) =
    ({ obj := fun v =>
         ⟨PolynomialTotalTerminals.diagramPolynomialTheory P v, ⟨P.rank v, D.toNaturalDiagramData.models v⟩⟩
       map := fun {_ _} e => polynomialNativeTotalH
         (T := PolynomialTotalTerminals.diagramPolynomialTheory P _)
         (W := PolynomialTotalTerminals.diagramPolynomialTheory P _)
         (P.interpretation ⟨_, _, e⟩) (D.toNaturalDiagramData.edge ⟨_, _, e⟩) } :
      P.shape.Vertex ⥤q TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) := rfl

/-- The direct semantic path construction is the accepted original reader,
by its original objects and every original generator. This retains the
original all-path relations and genuine Execution descent without reproving them. -/
private theorem semanticPolynomialPathDiagram_original (D : SemanticDiagram P R) :
    semanticPolynomialPathDiagram P D = ordinaryPolynomialPathDiagram P D.toNaturalDiagramData :=
  congrArg (fun data : P.shape.Vertex ⥤q
    TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R) => Paths.lift data)
      (semanticPolynomialGeneratorData_original P D)

/-- The same original whole vertex comparison acts on the direct semantic
paths. Its endpoints are already the identical main total-model objects. -/
private def semanticPolynomialPathComparison {D E : SemanticDiagram P R} (a : D ⟶ E) :
    semanticPolynomialPathDiagram P D ≅ semanticPolynomialPathDiagram P E :=
  pathComparisonOfGenerators _ _
    (fun v => (polynomialExecutionVertexTotal P v).mapIso (asIso a)) (by
      intro v w e
      rw [semanticPolynomialPathDiagram_generator P D ⟨v, w, e⟩,
        semanticPolynomialPathDiagram_generator P E ⟨v, w, e⟩]
      have comparison := (polynomialExecution_generator_square P a ⟨v, w, e⟩).symm
      dsimp only [polynomialExecutionVertexTotal, functorOfPointwiseHEq,
        Functor.mapIso, asIso, semanticPolynomialPathDiagram, Paths.lift] at comparison ⊢
      exact comparison)

/-- The original whole comparison is returned to the unchanged original
path-reader API through the internally generated equality of the two readers.
All ordinary H, original Law data, comparisons and Execution relations remain. -/
def originalPolynomialPathComparison {D E : SemanticDiagram P R} (a : D ⟶ E) :
    ordinaryPolynomialPathDiagram P D.toNaturalDiagramData ≅
      ordinaryPolynomialPathDiagram P E.toNaturalDiagramData :=
  (eqToIso (semanticPolynomialPathDiagram_original P D)).symm ≪≫
    semanticPolynomialPathComparison P a ≪≫ eqToIso (semanticPolynomialPathDiagram_original P E)

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end
