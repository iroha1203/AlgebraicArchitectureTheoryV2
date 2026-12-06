import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramNaturality
import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheorySemantics
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomExamples
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveModelMaps
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveMapExamples
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # Original raw maps in the closed-fixed and copying diagram modes

The independent vertices and every original primitive-preserving H are fed
into the actual total-diagram constructor. The existing all-Hom equivalences
recover the entire original raw map on every edge. Closed-fixed completion
recovery is exercised on the proper-domain, noninvertible projection model.

Implementation notes: no completed functor is an input of either raw-data
constructor. The concrete parallel diagram below is generated internally
from the original projection. All completion inverses and comparisons use
the already constructed evaluation equivalence.
-/

universe u j hj
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite AlgebraicGeometry

section ClosedFixed
variable {K : Signature.{u}} (fixedData : Structure K)
  {J : Type j} [Category.{hj} J]
  (theories : J → ClosedFixedTheory K)
  (models : ∀ i, (theories i).fixedModels fixedData)
  (translations : ∀ {i l : J}, (i ⟶ l) → (theories i ⟶ theories l))
  (maps : ∀ {i l : J} (f : i ⟶ l),
    LiteralMixed.LawfulVariableMaps (translations f) fixedData (models i) (models l))

/-- Original closed-fixed vertices and raw H generate the actual diagram data in Setting 7.1. -/
def closedFixedPrimitiveDiagram :
    PrimitiveTotalDiagramData (J := J) (ClosedFixedTheory.actualTheorySemantics fixedData) where
  theory := theories
  model := models
  translation := translations
  state f := LiteralMixed.fixedHomEquiv (translations f) fixedData (models _) (models _) (maps f)

/-- Reading any generated closed-fixed edge returns the whole original raw variable family and its conditions. -/
theorem closedFixedPrimitiveDiagram_raw_edge {i l : J} (f : i ⟶ l) :
    (LiteralMixed.fixedHomEquiv (translations f) fixedData (models i) (models l)).symm
      ((closedFixedPrimitiveDiagram fixedData theories models translations maps).state f) = maps f :=
  (LiteralMixed.fixedHomEquiv (translations f) fixedData (models i) (models l)).symm_apply_apply (maps f)

/-- Every actual closed-fixed arrow is reconstructed by the same raw edge classifier, without an image restriction. -/
theorem closedFixedPrimitiveDiagram_all_states {i l : J} (f : i ⟶ l)
    (h : FixedModel.Hom (models i) ((ClosedFixedTheory.pullback fixedData (translations f)).obj (models l))) :
    LiteralMixed.fixedHomEquiv (translations f) fixedData (models i) (models l)
      ((LiteralMixed.fixedHomEquiv (translations f) fixedData (models i) (models l)).symm h) = h :=
  (LiteralMixed.fixedHomEquiv (translations f) fixedData (models i) (models l)).apply_symm_apply h

/-- The generated state retains the original completed H at every sort and every original point. -/
theorem closedFixedPrimitiveDiagram_onSort {i l : J} (f : i ⟶ l)
    (s : (theories i).theory.signature.SortType) (x : (models i).model.obj.carrier s) :
    cast (ClosedFixedTheory.pullbackObj_carrier fixedData (translations f) (models l) s)
      ((FixedModel.Hom.modelHom ((closedFixedPrimitiveDiagram fixedData theories models translations maps).state f)).hom.onSort s x) =
      LiteralMixed.completeMaps (translations f) fixedData (models i) (models l) (maps f).val s x :=
  LiteralMixed.fixedHomEquiv_apply (translations f) fixedData (models i) (models l) (maps f) s x

end ClosedFixed

section Copying
variable (X : Scheme.{u}) {J : Type j} [Category.{hj} J]
  (theories : J → Theory.{u}) (models : ∀ i, CopyingTheory.Models (theories i) X)
  (translations : ∀ {i l : J}, (i ⟶ l) → Interpretation (theories i) (theories l))
  (maps : ∀ {i l : J} (f : i ⟶ l), CopyingTheory.PrimitiveModelMap (translations f) (models i) (models l))

/-- The copying mode uses its actual row on all original models over the chosen scheme. -/
abbrev copyingDiagramSemantics := (CopyingTheory.copyingRows.row (op X)).toPseudoFunctor'

/-- Original sheaf models, interpretation representatives and primitive sheaf maps generate actual total data. -/
def copyingPrimitiveDiagram : PrimitiveTotalDiagramData (J := J) (copyingDiagramSemantics X) where
  theory := theories
  model := models
  translation f := Theory.ofInterpretation (translations f)
  state f := (maps f).toModelHom

/-- The entire original copying primitive map, including all its original preservation conditions, is recovered. -/
theorem copyingPrimitiveDiagram_raw_edge {i l : J} (f : i ⟶ l) :
    CopyingTheory.PrimitiveModelMap.ofModelHom
      ((copyingPrimitiveDiagram X theories models translations maps).state f) = maps f :=
  CopyingTheory.PrimitiveModelMap.ofModelHom_toModelHom (maps f)

/-- Every native copying H occurs, with the entire native arrow recovered in the opposite direction. -/
theorem copyingPrimitiveDiagram_all_states {i l : J} (f : i ⟶ l)
    (h : models i ⟶ (CopyingTheory.pullback (translations f) X).obj (models l)) :
    (CopyingTheory.PrimitiveModelMap.ofModelHom h).toModelHom = h :=
  CopyingTheory.PrimitiveModelMap.toModelHom_ofModelHom h

/-- Every edge preserves the whole original sheaf morphism at every sort, rather than only its global sections. -/
theorem copyingPrimitiveDiagram_onSort {i l : J} (f : i ⟶ l) (s) :
    ((copyingPrimitiveDiagram X theories models translations maps).state f).hom.onSort s = (maps f).val s := rfl

end Copying

namespace PrimitiveDiagramNativeExamples

/-- The actual closed-fixed semantic action on the original Bool fixed reduct. -/
abbrev fixedSemantics := ClosedFixedTheory.actualTheorySemantics NameOnlyBasicExamples.fixedData

/-- The independently supplied proper-domain source in the actual total category. -/
def projectionSource : TotalCategory fixedSemantics :=
  ⟨LiteralMixedPartialExamples.endpointTheory, LiteralMixedPartialExamples.source⟩

/-- The independently supplied target retains the original target observation. -/
def projectionTarget : TotalCategory fixedSemantics :=
  ⟨LiteralMixedPartialExamples.endpointTheory, LiteralMixedPartialExamples.target true false id⟩

/-- The original noninvertible H is used as an actual total arrow, with its original quotient translation. -/
def projectionChange : projectionSource ⟶ projectionTarget :=
  ⟨LiteralMixedLawExamples.arrow, LiteralMixedFixedHomExamples.projectionHom⟩

/-- Actual totalization does not replace the noninvertible H by an endpoint isomorphism. -/
theorem projectionChange_not_isIso : ¬ IsIso projectionChange := by
  intro h
  exact LiteralMixedFixedHomExamples.projection_not_isIso
    ((total_isIso_iff fixedSemantics projectionChange).1 h).2

/-- A genuine ordinary parallel diagram is generated from the same independent source, target and H. -/
def projectionDiagram : WalkingParallelPair ⥤ TotalCategory fixedSemantics :=
  parallelPair projectionChange projectionChange

/-- A completion of the full fixed diagram is generated internally from the original noninvertible change. -/
def projectionCompletion : DiagramCompletion (𝟭 WalkingParallelPair) projectionDiagram :=
  diagramCompletionObj (𝟭 WalkingParallelPair) projectionDiagram projectionDiagram
    (CategoryTheory.Functor.leftUnitor projectionDiagram)

/-- The primitive inverse reads every original theory, native model, H and fixed γ/state from that actual object. -/
def projectionPrimitive : PrimitiveTotalCompletion fixedSemantics (𝟭 WalkingParallelPair) projectionDiagram :=
  readPrimitiveTotalCompletion fixedSemantics (𝟭 WalkingParallelPair) projectionDiagram projectionCompletion

/-- Whole-object recovery restores the fixed identification as well as every ordinary edge of the same model. -/
theorem projection_whole_recovery :
    lawfulPrimitiveTotalCompletionEval fixedSemantics (𝟭 WalkingParallelPair) projectionDiagram projectionPrimitive =
      projectionCompletion :=
  evaluate_readPrimitiveTotalCompletion fixedSemantics (𝟭 WalkingParallelPair) projectionDiagram projectionCompletion

/-- The recovered original edge is literally the same noninvertible native H, with no choice of representative. -/
theorem projection_edge_recovery :
    projectionPrimitive.val.diagram.edge WalkingParallelPairHom.left = projectionChange := rfl

/-- The generated diagram still contains the original noninvertible edge after the full primitive reader. -/
theorem projection_primitive_edge_not_isIso :
    ¬ IsIso (projectionPrimitive.val.diagram.edge WalkingParallelPairHom.left) :=
  projectionChange_not_isIso

/-- Every actual comparison between completions of this concrete model survives both inverse functors whole. -/
theorem projection_all_actual_comparisons
    {A B : DiagramCompletion (𝟭 WalkingParallelPair) projectionDiagram} (h : A ⟶ B) :
    let e := primitiveTotalDiagramEvaluationEquivalence fixedSemantics (𝟭 WalkingParallelPair) projectionDiagram
    (e.counitIso.app A).inv ≫ e.functor.map (e.inverse.map h) ≫ (e.counitIso.app B).hom = h :=
  diagramEquivalence_actual_hom_roundtrip
    (primitiveTotalDiagramEvaluationEquivalence fixedSemantics (𝟭 WalkingParallelPair) projectionDiagram) h

/-- The concrete copying positive map is recovered as the entire original primitive sheaf map. -/
theorem copying_original_H_recovery :
    CopyingTheory.PrimitiveModelMap.ofModelHom CopyingPrimitiveExamples.positive.toModelHom =
      CopyingPrimitiveExamples.positive :=
  CopyingTheory.PrimitiveModelMap.ofModelHom_toModelHom CopyingPrimitiveExamples.positive

/-- The same native copying H has noninjective state sections, so ordinary edges cannot be confined to isomorphisms. -/
theorem copying_original_H_noninjective :
    ¬ Function.Injective ((CopyingPrimitiveExamples.positive.val false).val.app
      (op (Over.mk (𝟙 CopyingPrimitiveExamples.base)))) :=
  CopyingPrimitiveExamples.positive_state_not_injective

/-- Independent lawful copying vertices do not make the incorrect identity H preserve the original proper domain. -/
theorem copying_wrong_original_H :
    ¬ CopyingTheory.TranslatedPreserves (Interpretation.identity PrimitiveComparisonExamples.theory)
      (CopyingPrimitiveExamples.endpoint false true) (CopyingPrimitiveExamples.endpoint false false)
      (fun _s => SHIGURE.Copying.constantCarrierMap CopyingPrimitiveExamples.base (id : Bool → Bool)) :=
  CopyingPrimitiveExamples.identity_domain_fails

end PrimitiveDiagramNativeExamples
end SHIGURE.ConstrainedChanges
