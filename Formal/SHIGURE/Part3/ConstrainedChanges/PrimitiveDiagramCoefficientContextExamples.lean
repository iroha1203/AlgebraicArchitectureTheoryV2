import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramNativeModes
import Formal.SHIGURE.Part3.SemanticChanges.SetAuxiliaryPartialContextExamples
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveMapExamples
import Formal.SHIGURE.Part3.SemanticChanges.SetChosenInterpretationsExamples
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # Actual nonflat coefficient and proper-context diagram consumers

The same native copying change is transported from Spec ℤ to Spec (ℤ/2).
Flatness is neither required nor true. The proper-context example uses the
original chosen proof trees and an actual selected model; changing an original
unit, compositor or identification leaf destroys the asserted closure.

Implementation notes: both diagrams are generated from explicit original
vertices and edges. Actual coefficient/context functors are consumed by the
primitive evaluation/read inverse, including the entire fixed identification.
No completed transport family or completion equivalence is an input field.
-/

universe b hb w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges.PrimitiveDiagramCoefficientContextExamples
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The actual copying coefficient family is assembled from its original rows and proved comparisons. -/
def copyingFamily : CoefficientTheoryFamily Schemeᵒᵖ Theory :=
  CopyingTheory.copyingRows.assemble CopyingTheory.copyingUnitNatural CopyingTheory.copyingCompNatural

/-- Base for the transport example of Theorem 8.12. The characteristic-two spectrum receives the
copying diagram by pullback along the map induced by integer reduction modulo two. -/
abbrev modTwoBase := Spec (CommRingCat.of (ZMod 2))

/-- The actual coefficient morphism is induced by the original integer reduction ring map. -/
def reduction : modTwoBase ⟶ CopyingPrimitiveExamples.base :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))

/-- Reduction modulo two is nonflat: its nonzero unit is killed by the nonzero integer two. -/
theorem reduction_not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro flat
  letI : Module.Flat ℤ (ZMod 2) := flat
  have regular : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (by simp)
  have killed : (2 : ℤ) • (1 : ZMod 2) = 0 := by
    change (2 : ZMod 2) = 0
    exact ZMod.natCast_self 2
  exact one_ne_zero (regular.right_eq_zero_of_smul killed)

/-- The original source copying model is an actual vertex over Spec ℤ. -/
def copyingSource : TotalCategory (copyingDiagramSemantics CopyingPrimitiveExamples.base) :=
  ⟨PrimitiveComparisonExamples.theory, CopyingPrimitiveExamples.endpoint true true⟩

/-- The independent original target copying model is an actual vertex over Spec ℤ. -/
def copyingTarget : TotalCategory (copyingDiagramSemantics CopyingPrimitiveExamples.base) :=
  ⟨PrimitiveComparisonExamples.theory, CopyingPrimitiveExamples.endpoint false false⟩

/-- The original primitive sheaf H supplies the native total edge before coefficient transport. -/
def copyingChange : copyingSource ⟶ copyingTarget :=
  ⟨Theory.ofInterpretation (Interpretation.identity PrimitiveComparisonExamples.theory),
    CopyingPrimitiveExamples.positive.toModelHom⟩

/-- The whole copying diagram is generated from the same original source, target and H. -/
def copyingDiagram : WalkingParallelPair ⥤ TotalCategory (copyingDiagramSemantics CopyingPrimitiveExamples.base) :=
  parallelPair copyingChange copyingChange

/-- The original copying diagram is fixed in full, including both ordinary edges. -/
def copyingCompletion : DiagramCompletion (𝟭 WalkingParallelPair) copyingDiagram :=
  diagramCompletionObj (𝟭 WalkingParallelPair) copyingDiagram copyingDiagram
    (CategoryTheory.Functor.leftUnitor copyingDiagram)

/-- The original primitive reader is applied to that native copying completion. -/
def copyingPrimitive : PrimitiveTotalCompletion (copyingDiagramSemantics CopyingPrimitiveExamples.base)
    (𝟭 WalkingParallelPair) copyingDiagram :=
  readPrimitiveTotalCompletion _ _ _ copyingCompletion

/-- The original primitive reader keeps the entire native source edge before any coefficient functor is applied. -/
theorem copying_original_edge :
    copyingPrimitive.val.diagram.edge WalkingParallelPairHom.left = copyingChange := rfl

/-- An actual coefficient strong transformation keeps the whole base arrow, independently of its fiber models. -/
private theorem native_coefficient_base {B : Type b} [Category.{hb} B]
    (F G : TheorySemantics.{b,hb,w,hw} B) (a : F ⟶ G)
    {M N : TotalCategory F} (h : M ⟶ N) :
    ((CategoryTheory.Pseudofunctor.CoGrothendieck.map a).map h).base = h.base := rfl

/-- Actual nonflat coefficient transport uses the original copying strong transformation, including χ. -/
def reductionFunctor : TotalCategory (copyingDiagramSemantics CopyingPrimitiveExamples.base) ⥤
    TotalCategory (copyingDiagramSemantics modTwoBase) :=
  CategoryTheory.Pseudofunctor.CoGrothendieck.map
    (F := copyingDiagramSemantics CopyingPrimitiveExamples.base)
    (G := copyingDiagramSemantics modTwoBase) (copyingFamily.map reduction.op.toLoc)

/-- The nonflat change acts on original primitive data through the already constructed actual transport. -/
def reducedPrimitive : PrimitiveTotalCompletion (copyingDiagramSemantics modTwoBase)
    (𝟭 WalkingParallelPair) (copyingDiagram ⋙ reductionFunctor) :=
  (primitiveCoefficientDiagramTransport copyingFamily reduction.op (𝟭 WalkingParallelPair) copyingDiagram).obj
    copyingPrimitive

/-- Every original whole edge is transported by the actual coefficient functor even though the ring change is nonflat. -/
theorem reduction_original_edge :
    reducedPrimitive.val.diagram.edge WalkingParallelPairHom.left = reductionFunctor.map copyingChange := by
  have transported := primitiveCoefficientDiagramTransport_edge copyingFamily reduction.op
    (𝟭 WalkingParallelPair) copyingDiagram copyingPrimitive WalkingParallelPairHom.left
  exact transported.trans (congrArg (fun h : copyingSource ⟶ copyingTarget => reductionFunctor.map h)
    copying_original_edge)

/-- The same native coefficient transport keeps the original quotient-theory arrow exactly. -/
theorem reduction_original_translation :
    (reducedPrimitive.val.diagram.edge WalkingParallelPairHom.left).base = copyingChange.base := by
  have whole := congrArg
    (fun h : reductionFunctor.obj copyingSource ⟶ reductionFunctor.obj copyingTarget => h.base)
    reduction_original_edge
  exact whole.trans (native_coefficient_base
    (copyingDiagramSemantics CopyingPrimitiveExamples.base) (copyingDiagramSemantics modTwoBase)
    (copyingFamily.map reduction.op.toLoc) copyingChange)

/-- Whole recovery after nonflat transport preserves the full fixed α, rather than merely individual model objects. -/
theorem reduction_whole_recovery :
    lawfulPrimitiveTotalCompletionEval (copyingDiagramSemantics modTwoBase) (𝟭 WalkingParallelPair)
      (copyingDiagram ⋙ reductionFunctor) reducedPrimitive =
      (diagramCompletionPostcompose (𝟭 WalkingParallelPair) copyingDiagram reductionFunctor).obj
        (lawfulPrimitiveTotalCompletionEval (copyingDiagramSemantics CopyingPrimitiveExamples.base)
          (𝟭 WalkingParallelPair) copyingDiagram copyingPrimitive) :=
  evaluate_readPrimitiveTotalCompletion _ _ _ _

/-- All actual comparisons of the nonflat-changed model are recovered whole by the same two inverse functors. -/
theorem reduction_all_comparisons
    {A B : DiagramCompletion (𝟭 WalkingParallelPair) (copyingDiagram ⋙ reductionFunctor)} (h : A ⟶ B) :
    let e := primitiveTotalDiagramEvaluationEquivalence (copyingDiagramSemantics modTwoBase)
      (𝟭 WalkingParallelPair) (copyingDiagram ⋙ reductionFunctor)
    (e.counitIso.app A).inv ≫ e.functor.map (e.inverse.map h) ≫ (e.counitIso.app B).hom = h :=
  diagramEquivalence_actual_hom_roundtrip
    (primitiveTotalDiagramEvaluationEquivalence _ _ _) h

/-- The original chosen representative, unitor and compositor, with their actual required leaves. -/
abbrev choices := SetTheory.ChosenExamples.choices false false

/-- The proper retained context uses the original false required leaf. -/
def retained : choices.ClosedContextFamily :=
  ⟨fun _ => SetTheory.ChosenExamples.keep false,
    SetTheory.ChosenExamples.closed_detects_unit_and_composition.1⟩

/-- Every primitive preservation condition is vacuous for the empty source declaration context. -/
private theorem empty_representative_supported :
    SetTheory.RepresentativeSupported SetTheory.ChosenExamples.representative
      (DeclarationContext.empty SetTheory.ChosenExamples.presentation)
      (DeclarationContext.empty SetTheory.ChosenExamples.presentation) where
  sorts _ h := False.elim h
  operations _ h := False.elim h
  relations _ h := False.elim h
  domains _ h := False.elim h
  total _ h := False.elim h
  quantity _ h := False.elim h
  partialDefined _ h := False.elim h
  definedPartial _ h := False.elim h
  preserves _ h := False.elim h

/-- Restricting a specifically chosen comparison to the empty declaration context retains every required tree. -/
private theorem empty_comparison_supported
    {I K : Interpretation SetTheory.ChosenExamples.presentation.theory SetTheory.ChosenExamples.presentation.theory}
    (w : SetTheory.ComparisonWitness I K) :
    SetTheory.ComparisonSupported w (DeclarationContext.empty SetTheory.ChosenExamples.presentation)
      (DeclarationContext.empty SetTheory.ChosenExamples.presentation) where
  operation _ h := False.elim h
  relation _ h := False.elim h
  partialDomain _ h := False.elim h

/-- The smaller original context is genuinely closed under every original representative and chosen tree. -/
def empty : choices.ClosedContextFamily := by
  refine ⟨fun _ => DeclarationContext.empty SetTheory.ChosenExamples.presentation, ?_⟩
  exact {
    representative := fun _ => empty_representative_supported
    unit := fun _ => empty_comparison_supported _
    composition := fun _ _ => empty_comparison_supported _
    identificationLeft := fun a => nomatch a
    identificationRight := fun a => nomatch a
    identification := fun a => nomatch a }

/-- This is an actual closed-context inclusion, on the same original chosen data. -/
theorem empty_le_retained : empty ≤ retained := fun _ _ h => False.elim h

/-- The inclusion is proper: the retained primitive relation is absent from the smaller context. -/
theorem context_inclusion_proper : ¬ retained ≤ empty := by
  intro h
  have bad := h (Discrete.mk ()) (show Declaration.relation () ∈
      (retained.val (Discrete.mk ())).declarations from Or.inl rfl)
  exact bad

/-- The original selected model supplies an actual native total vertex before context restriction. -/
def contextVertex : TotalCategory (choices.models retained).toPseudoFunctor' :=
  ⟨Discrete.mk (), SetTheory.ChosenExamples.trueSelectedModel⟩

/-- The ordinary diagram is generated from the selected model and its original identity H. -/
def contextDiagram : WalkingParallelPair ⥤ TotalCategory (choices.models retained).toPseudoFunctor' :=
  parallelPair (𝟙 contextVertex) (𝟙 contextVertex)

/-- The full original fixed context diagram is retained with its actual α. -/
def contextCompletion : DiagramCompletion (𝟭 WalkingParallelPair) contextDiagram :=
  diagramCompletionObj (𝟭 WalkingParallelPair) contextDiagram contextDiagram
    (CategoryTheory.Functor.leftUnitor contextDiagram)

/-- The whole primitive reader is applied before the actual context change. -/
def contextPrimitive : PrimitiveTotalCompletion (choices.models retained).toPseudoFunctor'
    (𝟭 WalkingParallelPair) contextDiagram := readPrimitiveTotalCompletion _ _ _ contextCompletion

/-- The generated proper-context change is the actual native model restriction on all objects and H. -/
def contextRestricted : PrimitiveTotalCompletion (choices.models empty).toPseudoFunctor'
    (𝟭 WalkingParallelPair) (contextDiagram ⋙ choices.contextModelRestriction empty_le_retained) :=
  (primitiveContextDiagramTransport choices empty_le_retained (𝟭 WalkingParallelPair) contextDiagram).obj
    contextPrimitive

/-- The proper-context consumer retains the entire actual restriction of every original ordinary H. -/
theorem context_original_edge :
    contextRestricted.val.diagram.edge WalkingParallelPairHom.left =
      (choices.contextModelRestriction empty_le_retained).map (𝟙 contextVertex) := rfl

/-- Evaluation after proper-context transport recovers the whole actual completion and its original fixed identification. -/
theorem context_whole_recovery :
    lawfulPrimitiveTotalCompletionEval (choices.models empty).toPseudoFunctor' (𝟭 WalkingParallelPair)
      (contextDiagram ⋙ choices.contextModelRestriction empty_le_retained) contextRestricted =
      (diagramCompletionPostcompose (𝟭 WalkingParallelPair) contextDiagram
        (choices.contextModelRestriction empty_le_retained)).obj
        (lawfulPrimitiveTotalCompletionEval (choices.models retained).toPseudoFunctor'
          (𝟭 WalkingParallelPair) contextDiagram contextPrimitive) :=
  evaluate_readPrimitiveTotalCompletion _ _ _ _

/-- Changing only the chosen unit or compositor leaf breaks closure of the same retained original context. -/
theorem wrong_original_context_trees :
    ¬ (SetTheory.ChosenExamples.choices true false).Closed
      (fun _ => SetTheory.ChosenExamples.keep false) ∧
    ¬ (SetTheory.ChosenExamples.choices false true).Closed
      (fun _ => SetTheory.ChosenExamples.keep false) :=
  SetTheory.ChosenExamples.closed_detects_unit_and_composition.2

/-- Proper partial contexts retain the original compound value and both actual domain proof trees. -/
theorem partial_context_original_positive :
    SetTheory.RepresentativeSupported SetTheory.AuxiliaryPartialExamples.representative
      SetTheory.AuxiliaryPartialExamples.sourceContext (SetTheory.AuxiliaryPartialExamples.targetContext true) :=
  SetTheory.AuxiliaryPartialExamples.supported

/-- Removing just the original backward leaf rejects the same partial interpretation and the same primitive declarations. -/
theorem partial_context_wrong_original_tree :
    ¬ SetTheory.RepresentativeSupported SetTheory.AuxiliaryPartialExamples.representative
      SetTheory.AuxiliaryPartialExamples.sourceContext (SetTheory.AuxiliaryPartialExamples.targetContext false) :=
  SetTheory.AuxiliaryPartialExamples.unsupported_without_backward

end SHIGURE.ConstrainedChanges.PrimitiveDiagramCoefficientContextExamples
