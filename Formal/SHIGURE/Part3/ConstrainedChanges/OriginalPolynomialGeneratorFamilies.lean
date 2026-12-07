import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialVertexComparisons
import Mathlib.CategoryTheory.Functor.Category

section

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
def semanticPolynomialPathDiagram (D : SemanticDiagram P R) :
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
theorem semanticPolynomialPathDiagram_original (D : SemanticDiagram P R) :
    semanticPolynomialPathDiagram P D = ordinaryPolynomialPathDiagram P D.toNaturalDiagramData :=
  congrArg (fun data : P.shape.Vertex ⥤q
    TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R) => Paths.lift data)
      (semanticPolynomialGeneratorData_original P D)

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end

section

/-! # Whole polynomial path comparisons from the original functor-valued generators

The original vertex functors and native H squares form a quiver diagram in
the functor category. Paths.lift and Functor.flip supply all-path naturality
and every original comparison. The generic evaluation readout is proved
before actual models occur. Original relation/Execution proofs are reused
through the same generated reader equality from the separately checked prefix.
-/

universe q hq c hc d hd u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section AbstractPointwisePathFactory
variable {Q : Type q} [Quiver.{hq} Q] {C : Type c} [Category.{hc} C]
  {E : Type d} [Category.{hd} E]

/-- Evaluation at one abstract object commutes with the free-path factory.
Only the existing Paths.ext and generator readouts are used; no native model
or native path induction is introduced. -/
theorem pathsLift_flip_object (data : Q ⥤q (C ⥤ E)) (X : C) :
    (Paths.lift data).flip.obj X =
      Paths.lift {
        obj := fun v => (data.obj v).obj X
        map := fun {_ _} e => (data.map e).app X } := by
  refine Paths.ext_functor rfl ?_
  intro a b e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change ((Paths.lift data).map e.toPath).app X = _
  exact (congrArg (fun f : data.obj a ⟶ data.obj b => f.app X)
    (Paths.lift_toPath (C := C ⥤ E) data e)).trans
      (Paths.lift_toPath (C := E)
        ({ obj := fun v => (data.obj v).obj X
           map := fun {_ _} f => (data.map f).app X } : Q ⥤q E) e).symm

end AbstractPointwisePathFactory

end SHIGURE.ConstrainedChanges
end

end

section

/-! # Isolated original native generator component

This scratch-only data definition is exactly the original app function,
with its expected native vertex-functor endpoints exposed independently.
No naturality theorem or NatTrans record is registered in this snapshot.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- Every original ordinary H, at its original independent lawful D,
with the exact endpoint type required by the existing vertex functors. -/
def polynomialVertexGeneratorApp {v w : P.shape.Vertex} (e : v ⟶ w) (D : SemanticDiagram P R) :
    (polynomialExecutionVertexTotal P v).obj D ⟶ (polynomialExecutionVertexTotal P w).obj D :=
  PolynomialTotalTerminals.diagramTotalChange D ⟨v, w, e⟩

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end

section

/-! # Original generator naturality via named component equalities -/

universe u c h
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

/-- Substitute the two horizontal arrows of an existing square by equality.
The term uses only congruence and transitivity of equality. -/
private theorem generatorSquare_congr {C : Type c} [CategoryStruct.{h} C]
    {X Y X' Y' : C} (left : X ⟶ X') (right : Y ⟶ Y')
    {oldSource source : X ⟶ Y} {oldTarget target : X' ⟶ Y'}
    (square : left ≫ oldTarget = oldSource ≫ right)
    (sourceEq : oldSource = source) (targetEq : oldTarget = target) :
    left ≫ target = source ≫ right :=
  (congrArg (fun f => left ≫ f) targetEq).symm.trans
    (square.trans (congrArg (fun f => f ≫ right) sourceEq))

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- At the pinned vertex-functor endpoints the named generator component
is the original total change. -/
private theorem polynomialVertexGeneratorApp_original {v w : P.shape.Vertex} (e : v ⟶ w)
    (D : SemanticDiagram P R) :
    (show (polynomialExecutionVertexTotal P v).obj D ⟶
        (polynomialExecutionVertexTotal P w).obj D from
      PolynomialTotalTerminals.diagramTotalChange D ⟨v, w, e⟩) =
      polynomialVertexGeneratorApp P e D := rfl

/-- The original comparison square gives naturality for the named original
generator component, on every original model and comparison. -/
theorem polynomialVertexGenerator_naturality {v w : P.shape.Vertex} (e : v ⟶ w)
    {D E : SemanticDiagram P R} (a : D ⟶ E) :
    (polynomialExecutionVertexTotal P v).map a ≫ polynomialVertexGeneratorApp P e E =
      polynomialVertexGeneratorApp P e D ≫ (polynomialExecutionVertexTotal P w).map a :=
  generatorSquare_congr (C := TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R))
    ((polynomialExecutionVertexTotal P v).map a) ((polynomialExecutionVertexTotal P w).map a)
    (polynomialExecution_generator_square P a ⟨v, w, e⟩)
    (polynomialVertexGeneratorApp_original P e D) (polynomialVertexGeneratorApp_original P e E)

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end

section

/-! # Original native generator record from its exact component and naturality

The NatTrans record consumes only the independently checked original app
and original naturality theorem. Its constructor performs no actual model
conversion or proof rewriting. The path/flip terminal remains unchanged.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The same original ordinary H and its original all-comparison square
form the native generator family, without any new completion input. -/
def polynomialVertexGeneratorFamily :
    P.shape.Vertex ⥤q (SemanticDiagram P R ⥤
      TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) where
  obj v := polynomialExecutionVertexTotal P v
  map {_ _} e := {
    app := polynomialVertexGeneratorApp P e
    naturality := fun {_ _} a => polynomialVertexGenerator_naturality P e a }

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end
