import ScratchD3.ReaderSemanticHostV30
import Mathlib.CategoryTheory.Functor.Category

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
private theorem pathsLift_flip_object (data : Q ⥤q (C ⥤ E)) (X : C) :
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

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- Each original ordinary H is a natural transformation between the same
native vertex functors. Its naturality is the already accepted original
whole square, on all original lawful records and every original gamma. -/
private def polynomialVertexGeneratorFamily :
    P.shape.Vertex ⥤q (SemanticDiagram P R ⥤
      TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) where
  obj v := polynomialExecutionVertexTotal P v
  map {v w} e := {
    app D := PolynomialTotalTerminals.diagramTotalChange D ⟨v, w, e⟩
    naturality := by
      intro D E a
      have comparison := polynomialExecution_generator_square P a ⟨v, w, e⟩
      dsimp only [polynomialExecutionVertexTotal, functorOfPointwiseHEq,
        Pseudofunctor.CoGrothendieck.category] at comparison ⊢
      exact comparison }

/-- The existing free-path factory and flip construct every path and all
original comparisons together, with exactly the same vertex-functor objects. -/
private def polynomialOriginalPathFamily : SemanticDiagram P R ⥤
    (Paths P.shape.Vertex ⥤ TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) :=
  (Paths.lift (polynomialVertexGeneratorFamily P)).flip

/-- Pointwise generator data are exactly the original main model/change
data, before any functor Laws or comparison components are considered. -/
private theorem polynomialVertexGeneratorFamily_original (D : SemanticDiagram P R) :
    ({ obj := fun v => ((polynomialVertexGeneratorFamily P).obj v).obj D
       map := fun {_ _} e => ((polynomialVertexGeneratorFamily P).map e).app D } :
      P.shape.Vertex ⥤q TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) =
    ({ obj := PolynomialTotalTerminals.diagramTotalModel D
       map := fun {_ _} e => PolynomialTotalTerminals.diagramTotalChange D ⟨_, _, e⟩ } :
      P.shape.Vertex ⥤q TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) := rfl

/-- The internally generated whole family reads the same original path
functor, using the cached generator-data equality and original reader equality.
The original named relations and genuine Execution descent are reused unchanged. -/
private theorem polynomialOriginalPathFamily_original (D : SemanticDiagram P R) :
    (polynomialOriginalPathFamily P).obj D =
      ordinaryPolynomialPathDiagram P D.toNaturalDiagramData :=
  (pathsLift_flip_object (polynomialVertexGeneratorFamily P) D).trans
    ((congrArg (fun data : P.shape.Vertex ⥤q
      TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R) => Paths.lift data)
        (polynomialVertexGeneratorFamily_original P D)).trans
      (semanticPolynomialPathDiagram_original P D))

/-- All original comparisons are obtained by the existing functor's mapIso,
then returned to the unchanged original reader API by the generated equality.
No independent comparison choices or invertibility of ordinary H is imposed. -/
def originalPolynomialPathComparison {D E : SemanticDiagram P R} (a : D ⟶ E) :
    ordinaryPolynomialPathDiagram P D.toNaturalDiagramData ≅
      ordinaryPolynomialPathDiagram P E.toNaturalDiagramData :=
  (eqToIso (polynomialOriginalPathFamily_original P D)).symm ≪≫
    (polynomialOriginalPathFamily P).mapIso (asIso a) ≪≫
      eqToIso (polynomialOriginalPathFamily_original P E)

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end
