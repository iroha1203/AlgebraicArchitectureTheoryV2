import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramNativeModes
import Formal.SHIGURE.Part3.SemanticChanges.TensorTheorySemantics

/-! # Original linear H and all native tensor diagram completions

Every tensor vertex is an original Lawful TensorStructure. Each edge is
specified by its original linear carrier family and its primitive operation
and quantity equations, at independently chosen endpoints. The actual tensor
row supplies all quotient theory pullbacks, η and κ; the total-diagram
constructor and its whole inverse apply to these exact native models.

Implementation notes: neither a finished model-valued functor nor a completed
equivalence is input data.
-/

universe u j hj k hk
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges Opposite

section NativeTensor
variable (k : Type u) [CommRing k] (R : CommAlgCat.{u} k)
  {J : Type j} [Category.{hj} J]
  (theories : J → TensorTheory.Presentation k)
  (models : ∀ i, SHIGURE.SemanticChanges.TensorTheory.Models (theories i) R)
  (translations : ∀ {i l : J}, (i ⟶ l) → TensorTheory.Interpretation (theories i) (theories l))
  (maps : ∀ {i l : J} (f : i ⟶ l), TensorStructure.Hom (models i).obj
    ((TensorTheory.modelPullback (translations f) R).obj (models l)).obj)

/-- The actual tensor row at arbitrary coefficient algebra and arbitrary original models. -/
abbrev tensorDiagramSemantics := ((TensorTheory.tensorRows k).row R).toPseudoFunctor'

/-- Independent tensor vertices, interpretation representatives and raw linear H generate native total data. -/
def tensorPrimitiveDiagram : PrimitiveTotalDiagramData (J := J) (tensorDiagramSemantics k R) where
  theory := theories
  model := models
  translation f := (translations f).arrow
  state f := ObjectProperty.homMk (maps f)

/-- The original whole linear carrier family and both primitive equations survive at every tensor edge. -/
theorem tensorPrimitiveDiagram_raw_edge {i l : J} (f : i ⟶ l) :
    ((tensorPrimitiveDiagram k R theories models translations maps).state f).hom = maps f := rfl

/-- All actual tensor arrows, rather than a selected image, are recovered from their original raw structure maps. -/
theorem tensorPrimitiveDiagram_all_states {i l : J} (f : i ⟶ l)
    (h : models i ⟶ (TensorTheory.modelPullback (translations f) R).obj (models l)) :
    (ObjectProperty.homMk h.hom : models i ⟶ (TensorTheory.modelPullback (translations f) R).obj (models l)) = h :=
  ObjectProperty.hom_ext _ rfl

/-- The whole original linear map is retained on every source sort, without imposing finite rank or flatness. -/
theorem tensorPrimitiveDiagram_onSort {i l : J} (f : i ⟶ l)
    (s : (theories i).signature.SortType) :
    ((tensorPrimitiveDiagram k R theories models translations maps).state f).hom.onSort s =
      (maps f).onSort s := rfl

variable {I : Type k} [Category.{hk} I] (ι : I ⥤ J)
  (fixed : I ⥤ TotalCategory (tensorDiagramSemantics k R))

/-- All original tensor completions and comparisons are recovered by the actual row's explicit
reader, unit and counit. The whole original-comparison inverse is
`primitiveTotalDiagramEvaluation_comparison_roundtrip (tensorDiagramSemantics k R) ι fixed`;
its independent λ/state/κ data are classified by `PrimitiveTotalCompletion.Comparison.homEquiv`. -/
def tensorPrimitiveCompletionEquivalence :
    PrimitiveTotalCompletion (tensorDiagramSemantics k R) ι fixed ≌ DiagramCompletion ι fixed :=
  primitiveTotalDiagramEvaluationEquivalence (tensorDiagramSemantics k R) ι fixed

/-- Whole native tensor completion recovery includes every original theory, model, H and fixed γ/state. -/
theorem tensorPrimitiveCompletion_whole_recovery (X : DiagramCompletion ι fixed) :
    lawfulPrimitiveTotalCompletionEval (tensorDiagramSemantics k R) ι fixed
      (readPrimitiveTotalCompletion (tensorDiagramSemantics k R) ι fixed X) = X :=
  evaluate_readPrimitiveTotalCompletion (tensorDiagramSemantics k R) ι fixed X


end NativeTensor

end SHIGURE.ConstrainedChanges
