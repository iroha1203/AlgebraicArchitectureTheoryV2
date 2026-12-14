import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveTensorDiagramMode
import Formal.SHIGURE.Part3.SemanticChanges.TensorPredicateExamples
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # Rational tensor diagrams for §8.3

A linear map fixes the designated constant while collapsing the other sort.
Killing the designated sort violates its original primitive equation.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges Opposite

namespace PrimitiveTensorDiagramExamples
open TensorTheory.PredicateExamples

/-- Base algebra for the tensor example of Theorem 8.12. The rational regular module supports a test
of which sort may be collapsed while preserving the designated constant. -/
def scalars : CommAlgCat ℚ := CommAlgCat.of ℚ ℚ

/-- The original linear H fixes the designated sort and collapses the other rational line. -/
def collapseMaps : TensorStructure.Hom rationalModel.obj rationalModel.obj where
  onSort
    | false => LinearMap.id
    | true => 0
  preservesTotal f xs := by cases f; rfl
  preservesQuantity q := nomatch q

/-- The original primitive equations turn those independent linear maps into an actual native model H. -/
def collapseHom : rationalModel ⟶ rationalModel := ObjectProperty.homMk collapseMaps

/-- The original constant remains one under the native tensor H. -/
theorem collapse_fixes_designated :
    collapseHom.hom.onSort false (rationalModel.obj.designated () rfl) = (1 : ℚ) := rfl

/-- The other sort of the same native H identifies distinct original rational states. -/
theorem collapse_not_injective : ¬ Function.Injective (collapseHom.hom.onSort true) := by
  intro injective
  have same : (0 : ℚ) = 1 := injective (by rfl)
  exact zero_ne_one same

/-- An incorrect linear H that kills the designated sort cannot satisfy the original nullary primitive equation. -/
theorem wrong_H_not_preserving :
    ¬ ∃ h : TensorStructure.Hom rationalModel.obj rationalModel.obj, h.onSort false = 0 := by
  rintro ⟨h, wrong⟩
  have designated := h.preserves_designated () rfl
  change h.onSort false (1 : ℚ) = (1 : ℚ) at designated
  rw [wrong] at designated
  exact zero_ne_one (show (0 : ℚ) = 1 from designated)

/-- The original identity interpretation has precisely the native target model as its pullback. -/
theorem identity_target :
    (TensorTheory.modelPullback (TensorTheory.Interpretation.identity theory) scalars).obj rationalModel = rationalModel :=
  congrArg (fun H : SHIGURE.SemanticChanges.TensorTheory.Models theory scalars ⥤ SHIGURE.SemanticChanges.TensorTheory.Models theory scalars => H.obj rationalModel)
    (TensorTheory.modelPullback_identity theory scalars)

/-- The independent tensor model is an object of the actual tensor total category. -/
def nativeVertex : TotalCategory (tensorDiagramSemantics ℚ scalars) := ⟨theory, rationalModel⟩

/-- The original noninjective H gives a total tensor edge, retaining its actual identity-pullback comparison. -/
def nativeChange : nativeVertex ⟶ nativeVertex :=
  ⟨(TensorTheory.Interpretation.identity theory).arrow, collapseHom ≫ eqToHom identity_target.symm⟩

/-- The tensor diagram is generated from that original primitive-preserving H. -/
def nativeDiagram : WalkingParallelPair ⥤ TotalCategory (tensorDiagramSemantics ℚ scalars) :=
  parallelPair nativeChange nativeChange

/-- The full fixed tensor diagram and its actual original α are packaged as a native completion. -/
def nativeCompletion : DiagramCompletion (𝟭 WalkingParallelPair) nativeDiagram :=
  diagramCompletionObj (𝟭 WalkingParallelPair) nativeDiagram nativeDiagram
    (CategoryTheory.Functor.leftUnitor nativeDiagram)

/-- The primitive tensor inverse reads the same whole model, translation, linear H and fixed identification. -/
def nativePrimitive : PrimitiveTotalCompletion (tensorDiagramSemantics ℚ scalars)
    (𝟭 WalkingParallelPair) nativeDiagram :=
  readPrimitiveTotalCompletion _ _ _ nativeCompletion

/-- Reading the concrete tensor edge returns the entire same total arrow, not merely its carrier functions. -/
theorem native_edge_recovery : nativePrimitive.val.diagram.edge WalkingParallelPairHom.left = nativeChange := rfl

/-- The full completion is recovered with its original fixed identification in the actual native tensor category. -/
theorem native_whole_recovery :
    lawfulPrimitiveTotalCompletionEval (tensorDiagramSemantics ℚ scalars) (𝟭 WalkingParallelPair)
      nativeDiagram nativePrimitive = nativeCompletion :=
  tensorPrimitiveCompletion_whole_recovery ℚ scalars (𝟭 WalkingParallelPair) nativeDiagram nativeCompletion

/-- On the same concrete rational tensor diagram, every whole original λ/state comparison and
its complete edge/fixed κ-conditions are restored by the actual all-Hom classifier. -/
theorem native_original_comparisons
    {A B : PrimitiveTotalCompletion (tensorDiagramSemantics ℚ scalars) (𝟭 WalkingParallelPair) nativeDiagram}
    (c : PrimitiveTotalCompletion.Comparison A B) :
    (PrimitiveTotalCompletion.Comparison.homEquiv A B).symm
      ((PrimitiveTotalCompletion.Comparison.homEquiv A B) c) = c :=
  (PrimitiveTotalCompletion.Comparison.homEquiv A B).symm_apply_apply c

/-- Every actual tensor comparison of these concrete fixed data is recovered in the opposite whole-Hom direction. -/
theorem native_all_comparisons
    {A B : DiagramCompletion (𝟭 WalkingParallelPair) nativeDiagram} (h : A ⟶ B) :
    let e := tensorPrimitiveCompletionEquivalence ℚ scalars (𝟭 WalkingParallelPair) nativeDiagram
    (e.counitIso.app A).inv ≫ e.functor.map (e.inverse.map h) ≫ (e.counitIso.app B).hom = h :=
  diagramEquivalence_actual_hom_roundtrip
    (tensorPrimitiveCompletionEquivalence ℚ scalars (𝟭 WalkingParallelPair) nativeDiagram) h

end PrimitiveTensorDiagramExamples
end SHIGURE.ConstrainedChanges
