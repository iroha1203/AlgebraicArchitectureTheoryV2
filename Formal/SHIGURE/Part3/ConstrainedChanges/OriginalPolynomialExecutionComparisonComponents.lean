import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.EqToHom
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialPathComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialExecutionComparisons

section

/-! # Components of equality transports between functors -/

universe c hc z hz
namespace SHIGURE.ConstrainedChanges
open CategoryTheory

section
variable {C : Type c} [Category.{hc} C] {Z : Type z} [Category.{hz} Z]
  {F F' G G' : C ⥤ Z}

/-- Evaluate equality-induced functor transports as object transports. -/
theorem comparisonTransport_hom_app
    (sourceFunctor : F' = F) (targetFunctor : G = G') (α : F ≅ G) (v : C)
    (sourceObject : F'.obj v = F.obj v) (targetObject : G.obj v = G'.obj v) :
    (eqToIso sourceFunctor ≪≫ α ≪≫ eqToIso targetFunctor).hom.app v =
      eqToHom sourceObject ≫ α.hom.app v ≫ eqToHom targetObject := by
  simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]

/-- Cancel the object transports after eliminating the functor equalities.
The component is compared heterogeneously before specializing endpoints. -/
private theorem comparisonTransport_hom_app_heq
    (sourceFunctor : F' = F) (targetFunctor : G = G') (α : F ≅ G) (v : C) :
    HEq ((eqToIso sourceFunctor ≪≫ α ≪≫ eqToIso targetFunctor).hom.app v)
      (α.hom.app v) := by
  cases sourceFunctor
  cases targetFunctor
  exact heq_of_eq
    ((comparisonTransport_hom_app rfl rfl α v rfl rfl).trans
      ((Category.id_comp _).trans (Category.comp_id _)))

/-- The component readout for a comparison transported with reversed source equality. -/
theorem comparisonTransport_hom_app_left
    (sourceFunctor : F = F') (targetFunctor : G = G') (α : F ≅ G) (v : C) :
    HEq (((eqToIso sourceFunctor).symm ≪≫ α ≪≫ eqToIso targetFunctor).hom.app v)
      (α.hom.app v) :=
  comparisonTransport_hom_app_heq sourceFunctor.symm targetFunctor α v

/-- The component readout for a comparison transported with reversed target equality. -/
theorem comparisonTransport_hom_app_right
    (sourceFunctor : F' = F) (targetFunctor : G' = G) (α : F ≅ G) (v : C) :
    HEq ((eqToIso sourceFunctor ≪≫ α ≪≫ (eqToIso targetFunctor).symm).hom.app v)
      (α.hom.app v) :=
  comparisonTransport_hom_app_heq sourceFunctor targetFunctor.symm α v

end
end SHIGURE.ConstrainedChanges

end

section

/-! # Original comparison component supplied by flip -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The free-path flip retains the original vertex functor's comparison
map as its component at each path vertex. -/
theorem polynomialOriginalPathFamily_mapIso_hom_app {D E : SemanticDiagram P R}
    (a : D ⟶ E) (v : Paths P.shape.Vertex) :
    ((polynomialOriginalPathFamily P).mapIso (asIso a)).hom.app v =
      (polynomialExecutionVertexTotal P v).map a :=
  Functor.flip_map_app (Paths.lift (polynomialVertexGeneratorFamily P)) a v

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end

section

/-! # Original vertex comparison on the original path readers -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The original path comparison reads the same native vertex component after
transport to the original path reader. -/
theorem originalPolynomialPathComparison_component {D E : SemanticDiagram P R}
    (a : D ⟶ E) (v : Paths P.shape.Vertex) :
    (originalPolynomialPathComparison P a).hom.app v =
      (polynomialExecutionVertexTotal P v).map a :=
  eq_of_heq ((comparisonTransport_hom_app_left
    (polynomialOriginalPathFamily_original P D)
    (polynomialOriginalPathFamily_original P E)
    ((polynomialOriginalPathFamily P).mapIso (asIso a)) v).trans
    (heq_of_eq (polynomialOriginalPathFamily_mapIso_hom_app P a v)))

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end

section

/-! # Original vertex comparison on the genuine Execution quotient -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- Mathlib's natural isomorphism lift uses the same component at every
vertex of the quotient, which has the original vertices as objects. -/
private theorem originalPolynomialExecutionComparison_lift_app {D E : SemanticDiagram P R}
    (a : D ⟶ E) (v : Paths P.shape.Vertex) :
    (originalPolynomialExecutionComparison P a).hom.app
        ((CategoryTheory.Quotient.functor P.shape.NamedRelation).obj v) =
      (originalPolynomialExecutionComparison_precompose P a).hom.app v :=
  CategoryTheory.Quotient.natTransLift_app P.shape.NamedRelation
    (originalPolynomialExecutionDiagram P D) (originalPolynomialExecutionDiagram P E)
    (originalPolynomialExecutionComparison_precompose P a).hom v

/-- At every Execution vertex the descended comparison is the same
native component of the original comparison. -/
theorem originalPolynomialExecutionComparison_component {D E : SemanticDiagram P R}
    (a : D ⟶ E) (v : P.shape.Execution) :
    (originalPolynomialExecutionComparison P a).hom.app v =
      (polynomialExecutionVertexTotal P v.as).map a :=
  match v with
  | ⟨v⟩ => eq_of_heq ((heq_of_eq
      (originalPolynomialExecutionComparison_lift_app P a v)).trans
      ((comparisonTransport_hom_app_right
        (originalPolynomialExecutionDiagram_precompose P D)
        (originalPolynomialExecutionDiagram_precompose P E)
        (originalPolynomialPathComparison P a) v).trans
        (heq_of_eq (originalPolynomialPathComparison_component P a v))))

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end
