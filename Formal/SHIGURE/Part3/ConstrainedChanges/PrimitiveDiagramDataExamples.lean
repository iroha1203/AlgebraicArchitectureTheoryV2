import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveSetDiagramData
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomExamples
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonSquareBasicExamples
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # Independent three-theory H and incorrect composite diagram inputs

These are actual original Part I models. The independently specified third
edge is tested against the other two. The ordinary walking triangle is the
existing `Fin 3` indexing category, and its semantic diagram is generated
only after the original primitive composition condition is proved. The
shared-fixed proper-domain projection also enters the fixed completion
constructor. Independent nonidentity theory/state comparisons enter the
actual total-diagram comparison and its separate negative tests.

Implementation notes: mathlib's two-composable-arrow constructor indexes
the three already supplied vertices. The raw third edge below remains an
independent input. Its false instance therefore fails the new raw diagram
Laws, rather than merely failing an unrelated standalone equation.
-/

universe z
noncomputable section
namespace SHIGURE.ConstrainedChanges.PrimitiveDiagramDataExamples
open CategoryTheory CategoryTheory.Limits SemanticChanges PrimitiveHorizontalBasicExamples

/-- Data-valued case analysis on the three actual vertices, using Fin's native recursor. -/
private def finThreeCases {motive : Fin 3 → Sort z}
    (zero : motive 0) (one : motive 1) (two : motive 2) (i : Fin 3) : motive i :=
  Fin.cases zero (Fin.cases one (Fin.cases two (fun q => Fin.elim0 q))) i

/-- The existing three independently chosen theories and models, indexed by the ordinary triangle. -/
private abbrev indexedVertices :=
  ComposableArrows.mk₂ firstChange.toTotalHom secondChange.toTotalHom

/-- The correctly translated original third edge, still supplied as primitive data. -/
abbrev correctThird := primitiveHorizontal firstChange secondChange

/-- An independently given third H has the same translated sort map, but the wrong carrier value. -/
def wrongThird : PrimitiveModelMap (secondInterpretation.comp firstInterpretation)
    (boolModel Unit) (boolModel (Fin 3)) :=
  ⟨fun _ _ => false, {
    total := fun s => nomatch s
    relation := fun s => nomatch s
    partialDomain := fun s => nomatch s
    partialValue := fun s => nomatch s
    quantity := fun s => nomatch s }⟩

/-- The supplied wrong primitive third edge differs from the actual composite on the original point. -/
theorem wrongThird_not_composite : wrongThird.toTotalHom ≠ firstChange.toTotalHom ≫ secondChange.toTotalHom := by
  intro wrong
  have raw := PrimitiveModelMap.toTotalHom_injective
    (wrong.trans (primitiveHorizontal_toTotalHom firstChange secondChange).symm)
  have value := congrArg (fun H : PrimitiveModelMap (secondInterpretation.comp firstInterpretation)
      (boolModel Unit) (boolModel (Fin 3)) => H.onSort () false) raw
  exact Bool.false_ne_true value

/-- Explicitly indexed native data recursion for the independent original triangle edges. -/
private def triangleEdges (third : PrimitiveModelMap (secondInterpretation.comp firstInterpretation)
    (boolModel Unit) (boolModel (Fin 3))) :
    (i l : Fin 3) → (i ⟶ l) →
      PrimitiveChangeRepresentative (indexedVertices.obj i).fiber (indexedVertices.obj l).fiber := by
  intro i
  refine finThreeCases
    (motive := fun i => ∀ l : Fin 3, (i ⟶ l) →
      PrimitiveChangeRepresentative (indexedVertices.obj i).fiber (indexedVertices.obj l).fiber)
    ?_ ?_ ?_ i
  · intro l
    refine finThreeCases
      (motive := fun l => ((0 : Fin 3) ⟶ l) →
        PrimitiveChangeRepresentative (indexedVertices.obj (0 : Fin 3)).fiber (indexedVertices.obj l).fiber)
      ?_ ?_ ?_ l <;> intro f
    · exact ⟨_, primitiveIdentity _⟩
    · exact ⟨_, firstChange⟩
    · exact ⟨_, third⟩
  · intro l
    refine finThreeCases
      (motive := fun l => ((1 : Fin 3) ⟶ l) →
        PrimitiveChangeRepresentative (indexedVertices.obj (1 : Fin 3)).fiber (indexedVertices.obj l).fiber)
      ?_ ?_ ?_ l <;> intro f
    · exact False.elim ((by decide : ¬ ((1 : Fin 3) ≤ 0)) (leOfHom f))
    · exact ⟨_, primitiveIdentity _⟩
    · exact ⟨_, secondChange⟩
  · intro l
    refine finThreeCases
      (motive := fun l => ((2 : Fin 3) ⟶ l) →
        PrimitiveChangeRepresentative (indexedVertices.obj (2 : Fin 3)).fiber (indexedVertices.obj l).fiber)
      ?_ ?_ ?_ l <;> intro f
    · exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 0)) (leOfHom f))
    · exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 1)) (leOfHom f))
    · exact ⟨_, primitiveIdentity _⟩

/-- Raw data at all triangle arrows keeps the chosen third H independent of the first two. -/
def triangleData (third : PrimitiveModelMap (secondInterpretation.comp firstInterpretation)
    (boolModel Unit) (boolModel (Fin 3))) : PrimitiveSetDiagramData (J := Fin 3) where
  theory i := (indexedVertices.obj i).base
  model i := (indexedVertices.obj i).fiber
  edge := fun {i} {l} f => triangleEdges third i l f

/-- The original point detects the failed raw H-composition condition in the new full diagram API. -/
theorem wrong_triangle_laws : ¬ (triangleData wrongThird).Laws := by
  intro law
  have h := (triangleData wrongThird).edge_composition law
    (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
  exact wrongThird_not_composite h

/-- A correct independent third edge evaluates to the two-edge semantic triangle on every original arrow. -/
private theorem triangle_edge_evaluation
    (third : PrimitiveModelMap (secondInterpretation.comp firstInterpretation)
      (boolModel Unit) (boolModel (Fin 3)))
    (correct : third.toTotalHom = firstChange.toTotalHom ≫ secondChange.toTotalHom)
    {i l : Fin 3} (f : i ⟶ l) :
    ((triangleData third).edge f).toTotalHom = indexedVertices.map f := by
  fin_cases i <;> fin_cases l
  · have h : f = 𝟙 (0 : Fin 3) := Subsingleton.elim _ _
    subst f
    exact (PrimitiveSetDiagramData.primitive_identity_total (indexedVertices.obj (0 : Fin 3)).fiber).trans
      (indexedVertices.map_id (0 : Fin 3)).symm
  · have h : f = homOfLE (show (0 : Fin 3) ≤ 1 by decide) := Subsingleton.elim _ _
    subst f
    rfl
  · have h : f = homOfLE (show (0 : Fin 3) ≤ 2 by decide) := Subsingleton.elim _ _
    subst f
    exact correct
  · exact False.elim ((by decide : ¬ ((1 : Fin 3) ≤ 0)) (leOfHom f))
  · have h : f = 𝟙 (1 : Fin 3) := Subsingleton.elim _ _
    subst f
    exact (PrimitiveSetDiagramData.primitive_identity_total (indexedVertices.obj (1 : Fin 3)).fiber).trans
      (indexedVertices.map_id (1 : Fin 3)).symm
  · have h : f = homOfLE (show (1 : Fin 3) ≤ 2 by decide) := Subsingleton.elim _ _
    subst f
    rfl
  · exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 0)) (leOfHom f))
  · exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 1)) (leOfHom f))
  · have h : f = 𝟙 (2 : Fin 3) := Subsingleton.elim _ _
    subst f
    exact (PrimitiveSetDiagramData.primitive_identity_total (indexedVertices.obj (2 : Fin 3)).fiber).trans
      (indexedVertices.map_id (2 : Fin 3)).symm

/-- The actual positive triangle proves all identities and every composable-pair condition. -/
theorem correct_triangle_laws : (triangleData correctThird).Laws := by
  have read : ∀ {i l : Fin 3} (f : i ⟶ l),
      ((triangleData correctThird).edge f).toTotalHom = indexedVertices.map f :=
    fun f => triangle_edge_evaluation correctThird (primitiveHorizontal_toTotalHom firstChange secondChange) f
  constructor
  · intro i
    apply (PrimitiveChangeRepresentative.related_iff_toTotalHom_eq _ _).2
    exact (read (𝟙 i)).trans ((indexedVertices.map_id i).trans
      (PrimitiveSetDiagramData.primitive_identity_total _).symm)
  · intro i l m f g
    apply (PrimitiveChangeRepresentative.related_iff_toTotalHom_eq _ _).2
    exact (read (f ≫ g)).trans ((indexedVertices.map_comp f g).trans
      ((congrArg₂ (fun a b => a ≫ b) (read f).symm (read g).symm).trans
        (primitiveHorizontal_toTotalHom _ _).symm))

/-- The new raw-data constructor generates an actual functor, including the supplied noninvertible edges. -/
def actualTriangle : Fin 3 ⥤ TotalModel :=
  (triangleData correctThird).toFunctor correct_triangle_laws

/-- Its complete composite edge retains the original independently supplied primitive class. -/
theorem actualTriangle_third_recovered :
    PrimitiveChangeQuotient.ofTotalHom
      (actualTriangle.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))) =
        PrimitiveChangeQuotient.mk (secondInterpretation.comp firstInterpretation) correctThird :=
  (triangleData correctThird).toFunctor_map_readback correct_triangle_laws
    (homOfLE (show (0 : Fin 3) ≤ 2 by decide))

/-- The actual triangle still collapses two distinct original source values on its first edge. -/
theorem actualTriangle_first_not_injective :
    ¬ Function.Injective ((TotalModel.state
      (actualTriangle.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)))).hom.onSort ()) := by
  intro h
  exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)


/-- The original shared-fixed quotient Hom is read back to all its lawful raw variable maps. -/
def sharedFixedRaw :=
  (LiteralMixed.fixedHomEquiv LiteralMixedLawExamples.arrow NameOnlyBasicExamples.fixedData
    LiteralMixedPartialExamples.source (LiteralMixedPartialExamples.target true false id)).symm
      LiteralMixedFixedHomExamples.projectionHom

/-- Re-evaluation recovers the entire original shared-fixed Hom, including the fixed reduct. -/
theorem sharedFixedRaw_recovered :
    LiteralMixed.fixedHomEquiv LiteralMixedLawExamples.arrow NameOnlyBasicExamples.fixedData
      LiteralMixedPartialExamples.source (LiteralMixedPartialExamples.target true false id)
        sharedFixedRaw = LiteralMixedFixedHomExamples.projectionHom :=
  (LiteralMixed.fixedHomEquiv LiteralMixedLawExamples.arrow NameOnlyBasicExamples.fixedData
    LiteralMixedPartialExamples.source (LiteralMixedPartialExamples.target true false id)).apply_symm_apply _

/-- Reconstruct the complete shared-fixed arrow from the independently read raw primitive H. -/
def sharedFixedRebuilt :=
  LiteralMixed.fixedHomEquiv LiteralMixedLawExamples.arrow NameOnlyBasicExamples.fixedData
    LiteralMixedPartialExamples.source (LiteralMixedPartialExamples.target true false id) sharedFixedRaw

/-- The actual independently supplied proper-domain projection gives both ordinary raw edges. -/
def sharedFixedData : PrimitiveFixedDiagramData (J := WalkingParallelPair)
    LiteralMixedPartialExamples.endpointTheory.theory where
  vertex
    | .zero => LiteralMixedPartialExamples.source.model
    | .one => ((ClosedFixedTheory.pullback NameOnlyBasicExamples.fixedData LiteralMixedLawExamples.arrow).obj
        (LiteralMixedPartialExamples.target true false id)).model
  edge f := by
    cases f
    · exact sharedFixedRebuilt.modelHom.hom
    · exact sharedFixedRebuilt.modelHom.hom
    · exact StructureMap.id _

/-- The proper-domain, partial-quantity and observation fixture satisfies all diagram identities and composites. -/
theorem sharedFixedData_laws : sharedFixedData.Laws := by
  constructor
  · intro i s x
    cases i <;> rfl
  · intro i l m f g s x
    cases f <;> cases g <;> rfl

/-- The original fixed-sort projection is an actual noninvertible edge of the newly generated diagram. -/
theorem sharedFixedDiagram_left_not_isIso :
    ¬ IsIso ((sharedFixedData.toFunctor sharedFixedData_laws).map WalkingParallelPairHom.left) := by
  intro h
  have hmap : (sharedFixedData.toFunctor sharedFixedData_laws).map WalkingParallelPairHom.left =
      LiteralMixedFixedHomExamples.projectionHom.modelHom :=
    congrArg FixedModel.Hom.modelHom sharedFixedRaw_recovered
  rw [hmap] at h
  apply LiteralMixedFixedHomExamples.projection_not_injective
  letI := h
  let e := asIso LiteralMixedFixedHomExamples.projectionHom.modelHom
  have left : Function.LeftInverse
      (e.inv.hom.onSort LiteralMixedPartialExamples.stateSort.val)
      (LiteralMixedFixedHomExamples.projectionHom.modelHom.hom.onSort LiteralMixedPartialExamples.stateSort.val) := by
    intro x
    have q := congrArg (fun t : LiteralMixedPartialExamples.source.model ⟶
        LiteralMixedPartialExamples.source.model =>
      t.hom.onSort LiteralMixedPartialExamples.stateSort.val x) e.hom_inv_id
    simpa only [Model.comp_apply, Model.id_apply] using q
  exact left.injective

/-- The raw shared-fixed diagram also reaches the independent completion API with its full fixed identification. -/
def sharedFixedCompletion : DiagramCompletion (𝟭 WalkingParallelPair)
    (sharedFixedData.toFunctor sharedFixedData_laws) :=
  sharedFixedData.toCompletion sharedFixedData_laws _ _ (fun _ => Iso.refl _) (by
    intro q r f
    simp only [Iso.refl_hom, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
    rfl)

open SetTotalIsoExamples TotalComparisonSquareBasicExamples

/-- The original ordinary maps for a parallel diagram, before any functor is generated. -/
private def parallelEdge (h : booleanTotal ⟶ booleanTotal) {i l : WalkingParallelPair}
    (f : i ⟶ l) : booleanTotal ⟶ booleanTotal := by
  cases f
  · exact h
  · exact h
  · exact 𝟙 _

/-- Actual total raw data is specified on independent Boolean models and its original base/state maps. -/
def parallelData (h : booleanTotal ⟶ booleanTotal) :
    PrimitiveTotalDiagramData (J := WalkingParallelPair) setTheorySemantics where
  theory _ := booleanTheory
  model _ := booleanModel
  translation f := (parallelEdge h f).base
  state f := (parallelEdge h f).fiber

/-- Raw parallel identities evaluate to the actual total identity, including its original η. -/
private theorem parallel_edge_identity (h : booleanTotal ⟶ booleanTotal) (i : WalkingParallelPair) :
    (parallelData h).edge (𝟙 i) = 𝟙 ((parallelData h).vertex i) := rfl

/-- All compositions of the original parallel edges satisfy the installed total category's composition law. -/
private theorem parallel_edge_composition (h : booleanTotal ⟶ booleanTotal)
    {i l m : WalkingParallelPair} (f : i ⟶ l) (g : l ⟶ m) :
    (parallelData h).edge (f ≫ g) = (parallelData h).edge f ≫ (parallelData h).edge g := by
  change parallelEdge h (f ≫ g) = parallelEdge h f ≫ parallelEdge h g
  cases f with
  | left =>
    cases g
    have source := congrArg
      (fun q : WalkingParallelPair.zero ⟶ WalkingParallelPair.one => parallelEdge h q)
      (WalkingParallelPairHom.comp_id WalkingParallelPairHom.left)
    exact source.trans (CategoryTheory.Category.comp_id h).symm
  | right =>
    cases g
    have source := congrArg
      (fun q : WalkingParallelPair.zero ⟶ WalkingParallelPair.one => parallelEdge h q)
      (WalkingParallelPairHom.comp_id WalkingParallelPairHom.right)
    exact source.trans (CategoryTheory.Category.comp_id h).symm
  | id i =>
    have source := congrArg (fun q : i ⟶ m => parallelEdge h q)
      (WalkingParallelPairHom.id_comp g)
    exact source.trans (CategoryTheory.Category.id_comp (parallelEdge h g)).symm

/-- The original actual Boolean edge theories satisfy every identity and composite equation. -/
theorem parallel_base_laws (h : booleanTotal ⟶ booleanTotal) : (parallelData h).BaseLaws := by
  constructor
  · intro i
    exact congrArg TotalModel.theory (parallel_edge_identity h i)
  · intro i l m f g
    exact congrArg TotalModel.theory (parallel_edge_composition h f g)

/-- The original Boolean states satisfy the complete η/κ formulas, without normalizing them away. -/
theorem parallel_state_laws (h : booleanTotal ⟶ booleanTotal) :
    (parallelData h).StateLaws (parallel_base_laws h) := by
  constructor
  · intro i
    obtain ⟨_, hs⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).1 (parallel_edge_identity h i)
    exact hs
  · intro i l m f g
    obtain ⟨_, hs⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).1 (parallel_edge_composition h f g)
    exact hs

/-- Every raw parallel square uses the originally supplied nonidentity theory and state comparisons. -/
theorem parallel_original_squares {i l : WalkingParallelPair} (f : i ⟶ l) :
    (TotalComparisonData.mk (comparisons.source) (comparisons.source)).Square
      ((parallelData changeFalse).edge f) ((parallelData changeTrue).edge f) := by
  cases f
  · exact positive_square
  · exact positive_square
  · apply (TotalComparisonData.square_iff _ _ _).2
    change comparisons.source.toHom ≫ (𝟙 booleanTotal) = (𝟙 booleanTotal) ≫ comparisons.source.toHom
    exact (CategoryTheory.Category.comp_id comparisons.source.toHom).trans
      (CategoryTheory.Category.id_comp comparisons.source.toHom).symm

/-- The new arbitrary-total diagram API preserves the original nonidentity λ at every vertex. -/
def parallelOriginalComparison :
    (parallelData changeFalse).toFunctor (parallel_base_laws _) (parallel_state_laws _) ≅
      (parallelData changeTrue).toFunctor (parallel_base_laws _) (parallel_state_laws _) :=
  (parallelData changeFalse).comparison (E := parallelData changeTrue)
    (parallel_base_laws changeFalse) (parallel_state_laws changeFalse)
    (parallel_base_laws changeTrue) (parallel_state_laws changeTrue)
    (fun _ => comparisons.source) parallel_original_squares

/-- Reading the actual new diagram comparison retains the original quotient-theory swap. -/
theorem parallelOriginalComparison_theory (i : WalkingParallelPair) :
    (parallelOriginalComparison.hom.app i).base = theorySwap.hom := rfl

/-- The same independent comparisons fail the state equation on the actual new raw left edge. -/
theorem parallel_wrong_state :
    ¬ (TotalComparisonData.mk comparisons.source comparisons.source).Square
      ((parallelData changeFalse).edge WalkingParallelPairHom.left)
      ((parallelData changeFalse).edge WalkingParallelPairHom.left) := negative_state_square

/-- The whole theory equation also remains independently testable on the new raw ordinary edges. -/
theorem parallel_wrong_theory :
    ¬ (TotalComparisonData.mk comparisons.source comparisons.source).Square
      ((parallelData changeIdentityTheory).edge WalkingParallelPairHom.left)
      ((parallelData changeFalse).edge WalkingParallelPairHom.left) := negative_theory_square


/-- A primitive-preserving constant family can still violate the required diagram identity. -/
def wrongFixedIdentity : PrimitiveFixedDiagramData (J := Discrete PUnit) booleanTheory where
  vertex _ := booleanModel
  edge _ := (carrierHom (fun _ => false)).hom

/-- The fixed-diagram Law predicate rejects a genuinely nonidentity raw identity H. -/
theorem wrongFixedIdentity_not_laws : ¬ wrongFixedIdentity.Laws := by
  intro law
  exact Bool.false_ne_true (law.identity (.mk PUnit.unit) false true)

/-- An independently supplied nonidentity theory edge at the identity violates the raw base condition. -/
def wrongTotalBase : PrimitiveTotalDiagramData (J := Discrete PUnit) setTheorySemantics where
  theory _ := booleanTheory
  model _ := booleanModel
  translation _ := theorySwap.hom
  state _ := changeFalse.fiber

/-- The total base predicate retains the original theory identity condition. -/
theorem wrongTotalBase_not_laws : ¬ wrongTotalBase.BaseLaws := by
  intro law
  exact theorySwap_nonidentity (law.identity (.mk PUnit.unit))

/-- The original identity theory with a constant state is different data from the total identity. -/
def wrongTotalState : PrimitiveTotalDiagramData (J := Discrete PUnit) setTheorySemantics where
  theory _ := booleanTheory
  model _ := booleanModel
  translation _ := 𝟙 booleanTheory
  state _ := changeIdentityTheory.fiber

/-- These base identities and composites remain valid independently of the wrong state. -/
theorem wrongTotalState_base_laws : wrongTotalState.BaseLaws := by
  constructor
  · intro i
    rfl
  · intro i l m f g
    exact (CategoryTheory.Category.id_comp (𝟙 booleanTheory)).symm

/-- The complete η/κ state predicate rejects the wrong identity state even when all base Laws hold. -/
theorem wrongTotalState_not_laws : ¬ wrongTotalState.StateLaws wrongTotalState_base_laws := by
  intro law
  have e := (wrongTotalState.toFunctor wrongTotalState_base_laws law).map_id (.mk PUnit.unit)
  change changeIdentityTheory = 𝟙 booleanTotal at e
  have raw := PrimitiveModelMap.toTotalHom_injective
    (e.trans (PrimitiveSetDiagramData.primitive_identity_total booleanModel).symm)
  have value := congrArg (fun H : PrimitiveModelMap (Interpretation.identity booleanTheory)
      booleanModel booleanModel => H.onSort false true) raw
  exact Bool.false_ne_true value

end SHIGURE.ConstrainedChanges.PrimitiveDiagramDataExamples
