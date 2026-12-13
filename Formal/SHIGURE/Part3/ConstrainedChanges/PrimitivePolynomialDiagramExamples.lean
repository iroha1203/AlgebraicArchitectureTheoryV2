import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitivePolynomialDiagramMode
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisNonlinearExamples
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # Original nonlinear polynomial edges and their completion recovery

The original q(q(x)) interpretation connects two different actual polynomial
theories. The independent natural model has its original required Law. The
locally free examples retain noninvertible collapse and reject the original
rectangular family that violates its nonlinear primitive equation.

Implementation notes: these edges generate ordinary parallel diagrams and
actual fixed completions. Their complete original primitive readers and all
completion comparisons are the same ones used for arbitrary small shapes.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PrimitivePolynomialDiagramExamples
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges PolynomialRealizations

/-- The original integer coefficient ring for the independent all-algebra model. -/
def scalars : CommRingCat := CommRingCat.of ℤ

/-- The original unary source theory of the nested quantity interpretation. -/
def sourceTheory : PolynomialTheory :=
  ⟨PolynomialNaturalMaps.ModelExamples.theory, inferInstance, inferInstance⟩

/-- The original many-sort target theory retains its nontrivial required Law. -/
def targetTheory : PolynomialTheory :=
  ⟨ActualModelExamples.theory, inferInstance, inferInstance⟩

/-- The independent nonlinear target, retaining all three original rank-one sorts. -/
def targetModel : NaturalModels ℤ targetTheory.obj :=
  ⟨fun _ => 1, ActualModelExamples.model⟩

/-- The independent interpreted source contains the original native x⁴ operation. -/
def sourceModel : NaturalModels ℤ sourceTheory.obj :=
  (interpretationPullbackFunctor NaturalInterpretationDegreeExamples.interpretation).obj targetModel

/-- Read the original all-algebra primitive H from the identity on the actual interpreted model. -/
def originalH : NaturalLinearPrimitiveChange NaturalInterpretationDegreeExamples.interpretation
    sourceModel.2 targetModel.2 :=
  (naturalChangeHomEquiv NaturalInterpretationDegreeExamples.interpretation sourceModel.2 targetModel.2).symm
    (𝟙 sourceModel)

/-- The original source vertex is an actual polynomial total object. -/
def source : TotalCategory (naturalPolynomialDiagramSemantics scalars) := ⟨sourceTheory, sourceModel⟩

/-- The original target vertex is independently retained in the same actual polynomial row. -/
def target : TotalCategory (naturalPolynomialDiagramSemantics scalars) := ⟨targetTheory, targetModel⟩

/-- The actual q(q(x)) edge is assembled from the original primitive H through the all-Hom classifier. -/
def nonlinearEdge : source ⟶ target :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation NaturalInterpretationDegreeExamples.interpretation),
    naturalChangeHomEquiv NaturalInterpretationDegreeExamples.interpretation sourceModel.2 targetModel.2 originalH⟩

/-- Native totalization recovers the whole original natural H, including all-algebra preservation. -/
theorem nonlinearEdge_original_H :
    (naturalChangeHomEquiv NaturalInterpretationDegreeExamples.interpretation sourceModel.2 targetModel.2).symm
      nonlinearEdge.fiber = originalH :=
  (naturalChangeHomEquiv NaturalInterpretationDegreeExamples.interpretation sourceModel.2 targetModel.2).symm_apply_apply originalH

/-- The same edge has precisely the native identity state on the whole interpreted source model. -/
theorem nonlinearEdge_state : nonlinearEdge.fiber = 𝟙 sourceModel :=
  (naturalChangeHomEquiv NaturalInterpretationDegreeExamples.interpretation sourceModel.2 targetModel.2).apply_symm_apply
    (𝟙 sourceModel)

/-- The original interpreted source has its original rank-one output coordinate. -/
def sourceOutputCoordinate : Fin (sourceModel.1 (sourceTheory.obj.signature.totalArity ()).output) := (0 : Fin 1)

/-- The actual source operation still evaluates the original nonlinear replacement to x⁴. -/
theorem nonlinear_source_value (S : Type) [CommRing S] [Algebra ℤ S]
    (xs : Assignment (fun _ : PolynomialNaturalMaps.ModelExamples.signature.SortType => Fin 1 → S) [()]) :
    (sourceModel.2.evaluate S).obj.total () xs sourceOutputCoordinate = (xs .here 0) ^ 4 :=
  NaturalInterpretationDegreeExamples.pulledModel_total S xs

/-- A state doubling cannot be inserted as a native edge on the same original nonlinear target model. -/
theorem incorrect_doubling_rejected :
    ¬ ∃ f : targetModel ⟶ targetModel,
      ∀ (x : Fin 1 → ℤ) (j : Fin 1), f.val.app ℤ .state x j = 2 * x j := by
  rintro ⟨f, wrong⟩
  apply ActualModelExamples.no_doubling_modelMap
  refine ⟨f.realModelHom ℤ, ?_⟩
  intro x j
  rw [NaturalLinearPrimitiveChange.realModelHom_apply]
  exact wrong x j

/-- The genuine ordinary diagram is generated internally from the original nonlinear edge. -/
def nonlinearDiagram : WalkingParallelPair ⥤ TotalCategory (naturalPolynomialDiagramSemantics scalars) :=
  parallelPair nonlinearEdge nonlinearEdge

/-- Fixing this whole original nonlinear diagram gives a completion with its actual original α. -/
def nonlinearCompletion : DiagramCompletion (𝟭 WalkingParallelPair) nonlinearDiagram :=
  diagramCompletionObj (𝟭 WalkingParallelPair) nonlinearDiagram nonlinearDiagram
    (CategoryTheory.Functor.leftUnitor nonlinearDiagram)

/-- The whole primitive inverse reads the original theories, models, H, γ and state identification. -/
def nonlinearPrimitive : PrimitiveTotalCompletion (naturalPolynomialDiagramSemantics scalars)
    (𝟭 WalkingParallelPair) nonlinearDiagram :=
  readPrimitiveTotalCompletion _ _ _ nonlinearCompletion

/-- The ordinary edge survives actual completion recovery as the same whole original theory/state arrow. -/
theorem nonlinear_edge_recovery :
    nonlinearPrimitive.val.diagram.edge WalkingParallelPairHom.left = nonlinearEdge := rfl

/-- The native diagram completion is restored with its full original fixed identification. -/
theorem nonlinear_completion_recovery :
    lawfulPrimitiveTotalCompletionEval (naturalPolynomialDiagramSemantics scalars) (𝟭 WalkingParallelPair)
      nonlinearDiagram nonlinearPrimitive = nonlinearCompletion :=
  naturalPolynomialPrimitiveCompletion_whole_recovery scalars (𝟭 WalkingParallelPair) nonlinearDiagram nonlinearCompletion

/-- Every original λ/state comparison on these nonlinear data is restored with all edge and fixed conditions. -/
theorem nonlinear_original_comparisons
    {A B : PrimitiveTotalCompletion (naturalPolynomialDiagramSemantics scalars)
      (𝟭 WalkingParallelPair) nonlinearDiagram} (c : PrimitiveTotalCompletion.Comparison A B) :
    (PrimitiveTotalCompletion.Comparison.homEquiv A B).symm
      ((PrimitiveTotalCompletion.Comparison.homEquiv A B) c) = c :=
  (PrimitiveTotalCompletion.Comparison.homEquiv A B).symm_apply_apply c

/-- Every actual comparison of these nonlinear polynomial completions survives the whole inverse functor. -/
theorem nonlinear_all_comparisons
    {A B : DiagramCompletion (𝟭 WalkingParallelPair) nonlinearDiagram} (h : A ⟶ B) :
    let e := primitiveTotalDiagramEvaluationEquivalence (naturalPolynomialDiagramSemantics scalars)
      (𝟭 WalkingParallelPair) nonlinearDiagram
    (e.counitIso.app A).inv ≫ e.functor.map (e.inverse.map h) ≫ (e.counitIso.app B).hom = h :=
  diagramEquivalence_actual_hom_roundtrip
    (primitiveTotalDiagramEvaluationEquivalence (naturalPolynomialDiagramSemantics scalars)
      (𝟭 WalkingParallelPair) nonlinearDiagram) h

/-- The independent locally free quadratic object is an actual polynomial total vertex. -/
def sheafVertex : TotalCategory (sheafPolynomialDiagramSemantics SheafPolynomialQuadraticExamples.base) :=
  ⟨targetTheory, SheafInterpretationExamples.quadratic⟩

/-- The noninvertible original collapse enters the actual row with its original identity-pullback equality. -/
def sheafCollapse : sheafVertex ⟶ sheafVertex :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation (Interpretation.identity targetTheory.obj)),
    SheafInterpretationExamples.collapse ≫
      eqToHom (congrArg (fun F : LocallyFreePolynomialModels SheafPolynomialQuadraticExamples.base targetTheory.obj ⥤
        LocallyFreePolynomialModels SheafPolynomialQuadraticExamples.base targetTheory.obj =>
        F.obj SheafInterpretationExamples.quadratic)
        (LocallyFreePolynomialModels.interpretationPullbackFunctor_identity
          (X := SheafPolynomialQuadraticExamples.base) (T := targetTheory.obj)).symm)⟩

/-- The same module-sheaf state family has genuinely noninjective native test states. -/
theorem sheaf_collapse_noninjective :
    ¬ Function.Injective (((LocallyFreePolynomialModels.evaluate SheafPolynomialQuadraticExamples.base
      (𝟙 SheafPolynomialQuadraticExamples.base)).map SheafInterpretationExamples.collapse).hom.onSort
      ActualModelExamples.SortName.state) :=
  SheafInterpretationExamples.collapse_not_injective

/-- The incorrect original rectangular family is rejected by the nonlinear primitive equations in this actual mode. -/
theorem sheaf_incorrect_rectangular_rejected :
    ¬ ∃ H : SheafInterpretationExamples.quadratic ⟶ SheafInterpretationExamples.rectangular,
      H.onSort = SheafPolynomialPreservationExamples.rectangularRawMaps :=
  SheafInterpretationExamples.rectangularRawMaps_noHom

/-- The same independent locally free H generates an ordinary noninvertible diagram. -/
def sheafDiagram : WalkingParallelPair ⥤ TotalCategory (sheafPolynomialDiagramSemantics SheafPolynomialQuadraticExamples.base) :=
  parallelPair sheafCollapse sheafCollapse

/-- The actual fixed diagram retains both copies of the original ordinary edge and its full identification. -/
def sheafCompletion : DiagramCompletion (𝟭 WalkingParallelPair) sheafDiagram :=
  diagramCompletionObj (𝟭 WalkingParallelPair) sheafDiagram sheafDiagram
    (CategoryTheory.Functor.leftUnitor sheafDiagram)

/-- The primitive reader retains the entire original sheaf diagram. -/
def sheafPrimitive : PrimitiveTotalCompletion (sheafPolynomialDiagramSemantics SheafPolynomialQuadraticExamples.base)
    (𝟭 WalkingParallelPair) sheafDiagram :=
  readPrimitiveTotalCompletion _ _ _ sheafCompletion

/-- The original whole sheaf edge is recovered, including its actual identity-pullback comparison. -/
theorem sheaf_edge_recovery :
    sheafPrimitive.val.diagram.edge WalkingParallelPairHom.left = sheafCollapse := rfl

/-- Whole completion recovery restores the noninvertible sheaf diagram and its full original fixed α. -/
theorem sheaf_completion_recovery :
    lawfulPrimitiveTotalCompletionEval (sheafPolynomialDiagramSemantics SheafPolynomialQuadraticExamples.base)
      (𝟭 WalkingParallelPair) sheafDiagram sheafPrimitive = sheafCompletion :=
  sheafPolynomialPrimitiveCompletion_whole_recovery SheafPolynomialQuadraticExamples.base
    (𝟭 WalkingParallelPair) sheafDiagram sheafCompletion

/-- Every actual comparison of the original sheaf completions is restored, including every theory/state component. -/
theorem sheaf_all_comparisons
    {A B : DiagramCompletion (𝟭 WalkingParallelPair) sheafDiagram} (h : A ⟶ B) :
    let e := primitiveTotalDiagramEvaluationEquivalence
      (sheafPolynomialDiagramSemantics SheafPolynomialQuadraticExamples.base)
      (𝟭 WalkingParallelPair) sheafDiagram
    (e.counitIso.app A).inv ≫ e.functor.map (e.inverse.map h) ≫ (e.counitIso.app B).hom = h :=
  diagramEquivalence_actual_hom_roundtrip
    (primitiveTotalDiagramEvaluationEquivalence
      (sheafPolynomialDiagramSemantics SheafPolynomialQuadraticExamples.base)
      (𝟭 WalkingParallelPair) sheafDiagram) h

/-- The original many-sort polynomial model under the already constructed nonidentity basis change. -/
def changedNatural : NaturalModels ℤ targetTheory.obj :=
  ⟨fun _ => 1, PolynomialBasisNonlinearExamples.changedModel⟩

/-- The existing original basis map gives a native primitive-preserving arrow back to the independent model. -/
def changedNaturalHom : changedNatural ⟶ targetModel :=
  NaturalModels.homOfNative PolynomialBasisNonlinearExamples.minusBasis.natural
    (fun S _ _ => ObjectProperty.homMk
      (ActualModelExamples.model.val.changeBasisInverse PolynomialBasisNonlinearExamples.minusBasis S))
    (fun _ _ _ _ _ => rfl)

/-- The inverse original basis family gives the native arrow into the independently changed model. -/
def changedNaturalInv : targetModel ⟶ changedNatural :=
  NaturalModels.homOfNative (PolynomialBasisNonlinearExamples.minusBasis⁻¹).natural
    (fun S _ _ => ObjectProperty.homMk
      (ActualModelExamples.model.val.changeBasisMap PolynomialBasisNonlinearExamples.minusBasis S))
    (fun _ _ _ _ _ => rfl)

/-- The original invertible basis families give a genuine native model isomorphism, including all original Laws. -/
def changedNaturalIso : changedNatural ≅ targetModel where
  hom := changedNaturalHom
  inv := changedNaturalInv
  hom_inv_id := by
    apply NaturalModels.hom_ext
    intro S inst alg s x
    change (PolynomialBasisNonlinearExamples.minusBasis⁻¹).natural.app S s
      (PolynomialBasisNonlinearExamples.minusBasis.natural.app S s x) = x
    exact PolynomialBasisFamily.inverse_apply PolynomialBasisNonlinearExamples.minusBasis S s x
  inv_hom_id := by
    apply NaturalModels.hom_ext
    intro S inst alg s x
    change PolynomialBasisNonlinearExamples.minusBasis.natural.app S s
      ((PolynomialBasisNonlinearExamples.minusBasis⁻¹).natural.app S s x) = x
    exact PolynomialBasisFamily.apply_inverse PolynomialBasisNonlinearExamples.minusBasis S s x

/-- The fixed identification connects different original nonlinear model structures. -/
theorem changedNatural_model_ne : changedNatural.2 ≠ targetModel.2 :=
  PolynomialBasisNonlinearExamples.changedModel_ne_original

/-- The fixed A component is genuinely negation on every coefficient algebra, rather than an identity map. -/
theorem changedNaturalIso_value (S : Type) [CommRing S] [Algebra ℤ S]
    (s : ActualModelExamples.signature.SortType) (x : Fin 1 → S) (j : Fin 1) :
    changedNaturalIso.hom.val.app S s x j = -x j :=
  PolynomialBasisNonlinearExamples.minusBasis_apply S s x j

/-- The original noninjective zero primitive change is a native fixed-theory H on the nonlinear Lawful model. -/
def naturalFixedH : targetModel ⟶ targetModel := PolynomialBasisNonlinearExamples.zeroChange

/-- The same original fixed H is noninjective on the actual integral state carrier. -/
theorem naturalFixedH_noninjective :
    ¬ Function.Injective ((naturalFixedH.realModelHom ℤ).hom.onSort ActualModelExamples.SortName.state) := by
  have values : (naturalFixedH.realModelHom ℤ).hom.onSort ActualModelExamples.SortName.state =
      (PolynomialBasisNonlinearExamples.zeroChange.toModelHom ℤ).hom.onSort ActualModelExamples.SortName.state := by
    funext x
    rw [NaturalLinearPrimitiveChange.realModelHom_apply, NaturalLinearPrimitiveChange.toModelHom_apply]
    rfl
  rw [values]
  exact PolynomialBasisNonlinearExamples.zeroChange_not_injective

/-- The actual fixed target diagram is generated from that original noninvertible H. -/
def naturalFixedDiagram : WalkingParallelPair ⥤ NaturalModels ℤ targetTheory.obj :=
  parallelPair naturalFixedH naturalFixedH

/-- Transport the same ordinary H by the independently supplied invertible primitive A/B. -/
def changedNaturalH : changedNatural ⟶ changedNatural :=
  changedNaturalIso.hom ≫ naturalFixedH ≫ changedNaturalIso.inv

/-- The independent source diagram retains the changed nonlinear primitive structure at both shared vertices. -/
def changedNaturalDiagram : WalkingParallelPair ⥤ NaturalModels ℤ targetTheory.obj :=
  parallelPair changedNaturalH changedNaturalH

/-- Every original fixed edge commutes with the nonidentity original basis maps. -/
def naturalFixedAlpha : changedNaturalDiagram ≅ naturalFixedDiagram :=
  NatIso.ofComponents (fun i => by cases i <;> exact changedNaturalIso) (fun f => by
    cases f <;> simp [changedNaturalDiagram, naturalFixedDiagram, changedNaturalH, Category.assoc])

/-- The nonstrict fixed completion retains the actual changed model, original noninvertible H and nonidentity α. -/
def naturalFixedCompletion : DiagramCompletion (𝟭 WalkingParallelPair) naturalFixedDiagram :=
  diagramCompletionObj (𝟭 WalkingParallelPair) naturalFixedDiagram changedNaturalDiagram
    (CategoryTheory.Functor.leftUnitor changedNaturalDiagram ≪≫ naturalFixedAlpha)

/-- The strict completion supplies the independent original fixed model and identity identification. -/
def naturalFixedTargetCompletion : DiagramCompletion (𝟭 WalkingParallelPair) naturalFixedDiagram :=
  diagramCompletionObj (𝟭 WalkingParallelPair) naturalFixedDiagram naturalFixedDiagram
    (CategoryTheory.Functor.leftUnitor naturalFixedDiagram)

/-- Read all original native fixed-theory vertex, H and A/B data from the nonstrict completion. -/
def naturalFixedPrimitive : NaturalPolynomialFixedCompletion scalars targetTheory
    (𝟭 WalkingParallelPair) naturalFixedDiagram :=
  readNaturalPolynomialFixedCompletion scalars targetTheory (𝟭 WalkingParallelPair)
    naturalFixedDiagram naturalFixedCompletion

/-- Read the original strict target without changing any of its original primitive data. -/
def naturalFixedTargetPrimitive : NaturalPolynomialFixedCompletion scalars targetTheory
    (𝟭 WalkingParallelPair) naturalFixedDiagram :=
  readNaturalPolynomialFixedCompletion scalars targetTheory (𝟭 WalkingParallelPair)
    naturalFixedDiagram naturalFixedTargetCompletion

/-- The full original changed H is restored as a native fixed-theory arrow. -/
theorem naturalFixed_edge_recovery :
    naturalFixedPrimitive.edge WalkingParallelPairHom.left = changedNaturalH := rfl

/-- Every original identity equation holds on the same native nonlinear model. -/
theorem naturalFixed_H_id (i : WalkingParallelPair) :
    naturalFixedPrimitive.edge (𝟙 i) = NaturalModels.identity (naturalFixedPrimitive.vertex i) :=
  naturalFixedPrimitive.identity i

/-- Every original composite equation retains the same whole natural primitive family. -/
theorem naturalFixed_H_comp {i l m : WalkingParallelPair} (f : i ⟶ l) (g : l ⟶ m) :
    naturalFixedPrimitive.edge (f ≫ g) = NaturalModels.compose
      (A := naturalFixedPrimitive.vertex i) (B := naturalFixedPrimitive.vertex l)
      (C := naturalFixedPrimitive.vertex m) (naturalFixedPrimitive.edge f) (naturalFixedPrimitive.edge g) :=
  naturalFixedPrimitive.composition f g

/-- Whole actual recovery restores the nonstrict source and its full nonidentity fixed α. -/
theorem naturalFixed_completion_recovery : naturalFixedPrimitive.evaluate = naturalFixedCompletion :=
  evaluate_readNaturalPolynomialFixedCompletion scalars targetTheory (𝟭 WalkingParallelPair)
    naturalFixedDiagram naturalFixedCompletion

/-- Reading the evaluated original native data restores every vertex, whole H and both original fixed inverse maps. -/
theorem naturalFixed_raw_recovery :
    readNaturalPolynomialFixedCompletion scalars targetTheory (𝟭 WalkingParallelPair)
      naturalFixedDiagram naturalFixedPrimitive.evaluate = naturalFixedPrimitive := by
  cases naturalFixedPrimitive
  rfl

/-- The original basis isomorphisms form a genuine comparison to the strict fixed completion. -/
def naturalFixedComparison : NaturalPolynomialFixedCompletion.Comparison
    naturalFixedPrimitive naturalFixedTargetPrimitive where
  vertexIso i := by cases i <;> exact changedNaturalIso
  edge f := by
    cases f with
    | left =>
      change changedNaturalH ≫ changedNaturalIso.hom = changedNaturalIso.hom ≫ naturalFixedH
      simp only [changedNaturalH, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    | right =>
      change changedNaturalH ≫ changedNaturalIso.hom = changedNaturalIso.hom ≫ naturalFixedH
      simp only [changedNaturalH, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    | id =>
      rename_i i
      cases i <;> change (𝟙 changedNatural) ≫ changedNaturalIso.hom = changedNaturalIso.hom ≫ (𝟙 targetModel)
      all_goals rw [Category.id_comp, Category.comp_id]
  fixed q := by
    cases q <;> change changedNaturalIso.hom ≫ (𝟙 targetModel) = (𝟙 changedNatural) ≫ changedNaturalIso.hom
    all_goals rw [Category.comp_id, Category.id_comp]

/-- The complete independent original comparison survives the actual Hom classifier, including all edge and fixed equations. -/
theorem naturalFixedComparison_whole_recovery :
    (NaturalPolynomialFixedCompletion.Comparison.homEquiv naturalFixedPrimitive naturalFixedTargetPrimitive).symm
      ((NaturalPolynomialFixedCompletion.Comparison.homEquiv naturalFixedPrimitive naturalFixedTargetPrimitive)
        naturalFixedComparison) = naturalFixedComparison :=
  (NaturalPolynomialFixedCompletion.Comparison.homEquiv naturalFixedPrimitive naturalFixedTargetPrimitive).symm_apply_apply
    naturalFixedComparison

/-- The actual total inclusion retains the original noninvertible H before the native theory η. -/
theorem naturalFixed_total_state :
    ((naturalPolynomialFixedInclusion scalars targetTheory).map naturalFixedH).fiber =
      naturalFixedH ≫ (polynomialCoefficientFamily.theoryUnit scalars targetTheory).hom.app targetModel :=
  naturalPolynomialFixedInclusion_state scalars targetTheory naturalFixedH

/-- The original whole nonlinear primitive H is restored after removing that actual η. -/
theorem naturalFixed_total_H_recovery :
    ((naturalPolynomialFixedInclusion scalars targetTheory).map naturalFixedH).fiber ≫
      (polynomialCoefficientFamily.theoryUnit scalars targetTheory).inv.app targetModel = naturalFixedH :=
  naturalPolynomialFixedInclusion_state_recovery scalars targetTheory naturalFixedH

/-- The fixed-theory locally free diagram retains the original noninvertible nonlinear collapse. -/
def sheafFixedDiagram : WalkingParallelPair ⥤ LocallyFreePolynomialModels
    SheafPolynomialQuadraticExamples.base targetTheory.obj :=
  parallelPair SheafInterpretationExamples.collapse SheafInterpretationExamples.collapse

/-- The source fixed-theory diagram uses the actual identity-pulled modules and original transported primitive H. -/
def sheafPulledDiagram : WalkingParallelPair ⥤ LocallyFreePolynomialModels
    SheafPolynomialQuadraticExamples.base targetTheory.obj :=
  sheafFixedDiagram ⋙ LocallyFreePolynomialModels.pullbackFunctor (𝟙 SheafPolynomialQuadraticExamples.base)

/-- The original native module identity comparison supplies the full nonliteral fixed α at every shared vertex. -/
def sheafFixedAlpha : sheafPulledDiagram ≅ sheafFixedDiagram :=
  NatIso.ofComponents
    (fun i => (LocallyFreePolynomialModels.pullbackId SheafPolynomialQuadraticExamples.base).app (sheafFixedDiagram.obj i))
    (fun f => (LocallyFreePolynomialModels.pullbackId SheafPolynomialQuadraticExamples.base).hom.naturality
      (sheafFixedDiagram.map f))

/-- The nonstrict sheaf completion keeps its actual module pullback identification, rather than replacing it by identity. -/
def sheafFixedCompletion : DiagramCompletion (𝟭 WalkingParallelPair) sheafFixedDiagram :=
  diagramCompletionObj (𝟭 WalkingParallelPair) sheafFixedDiagram sheafPulledDiagram
    (CategoryTheory.Functor.leftUnitor sheafPulledDiagram ≪≫ sheafFixedAlpha)

/-- The original native fixed-theory reader retains every original module map and both fixed A/B directions. -/
def sheafFixedPrimitive : SheafPolynomialFixedCompletion SheafPolynomialQuadraticExamples.base
    targetTheory (𝟭 WalkingParallelPair) sheafFixedDiagram :=
  readSheafPolynomialFixedCompletion SheafPolynomialQuadraticExamples.base targetTheory
    (𝟭 WalkingParallelPair) sheafFixedDiagram sheafFixedCompletion

/-- The edge readout is the entire original pulled module-sheaf collapse with all primitive conditions. -/
theorem sheafFixed_edge_recovery :
    sheafFixedPrimitive.edge WalkingParallelPairHom.left =
      (LocallyFreePolynomialModels.pullbackFunctor (𝟙 SheafPolynomialQuadraticExamples.base)).map
        SheafInterpretationExamples.collapse := rfl

/-- Every identity equation retains the original actual module identity and its primitive equations. -/
theorem sheafFixed_H_id (i : WalkingParallelPair) :
    sheafFixedPrimitive.edge (𝟙 i) = LocallyFreePolynomialModels.Hom.id (sheafFixedPrimitive.vertex i) :=
  sheafFixedPrimitive.identity i

/-- All original composite equations use the actual module-sheaf composite at the common middle model. -/
theorem sheafFixed_H_comp {i l m : WalkingParallelPair} (f : i ⟶ l) (g : l ⟶ m) :
    sheafFixedPrimitive.edge (f ≫ g) = LocallyFreePolynomialModels.Hom.comp
      (A := sheafFixedPrimitive.vertex i) (B := sheafFixedPrimitive.vertex l)
      (C := sheafFixedPrimitive.vertex m) (sheafFixedPrimitive.edge f) (sheafFixedPrimitive.edge g) :=
  sheafFixedPrimitive.composition f g

/-- Whole actual recovery retains the nonstrict original sheaf diagram and the complete native fixed α. -/
theorem sheafFixed_completion_recovery : sheafFixedPrimitive.evaluate = sheafFixedCompletion :=
  evaluate_readSheafPolynomialFixedCompletion SheafPolynomialQuadraticExamples.base targetTheory
    (𝟭 WalkingParallelPair) sheafFixedDiagram sheafFixedCompletion

/-- The reverse readout restores the whole original sheaf component packet, including all fixed module maps. -/
theorem sheafFixed_raw_recovery :
    readSheafPolynomialFixedCompletion SheafPolynomialQuadraticExamples.base targetTheory
      (𝟭 WalkingParallelPair) sheafFixedDiagram sheafFixedPrimitive.evaluate = sheafFixedPrimitive := by
  cases sheafFixedPrimitive
  rfl

/-- The fixed A component reads the original actual module-pullback unit, at every original sort. -/
theorem sheafFixedAlpha_onSort (i : WalkingParallelPair) (s : ActualModelExamples.signature.SortType) :
    (sheafFixedAlpha.hom.app i).onSort s =
      (Scheme.Modules.pullbackId SheafPolynomialQuadraticExamples.base).hom.app
        ((sheafFixedDiagram.obj i).str.carrier s) := rfl

/-- Every original comparison of the concrete nonliteral fixed sheaf data is classified without losing its fixed equation. -/
theorem sheafFixed_original_comparisons
    (c : SheafPolynomialFixedCompletion.Comparison sheafFixedPrimitive sheafFixedPrimitive) :
    (SheafPolynomialFixedCompletion.Comparison.homEquiv sheafFixedPrimitive sheafFixedPrimitive).symm
      ((SheafPolynomialFixedCompletion.Comparison.homEquiv sheafFixedPrimitive sheafFixedPrimitive) c) = c :=
  (SheafPolynomialFixedCompletion.Comparison.homEquiv sheafFixedPrimitive sheafFixedPrimitive).symm_apply_apply c

/-- The actual total sheaf state retains the independent original collapse followed by its native theory η. -/
theorem sheafFixed_total_state :
    ((sheafPolynomialFixedInclusion SheafPolynomialQuadraticExamples.base targetTheory).map
      SheafInterpretationExamples.collapse).fiber = SheafInterpretationExamples.collapse ≫
      (LocallyFreePolynomialModels.schemeCoefficientFamily.theoryUnit
        (Opposite.op SheafPolynomialQuadraticExamples.base) targetTheory).hom.app SheafInterpretationExamples.quadratic :=
  sheafPolynomialFixedInclusion_state SheafPolynomialQuadraticExamples.base targetTheory SheafInterpretationExamples.collapse

/-- Removing the native theory η restores the whole original module-sheaf H on this nonlinear model. -/
theorem sheafFixed_total_H_recovery :
    ((sheafPolynomialFixedInclusion SheafPolynomialQuadraticExamples.base targetTheory).map
      SheafInterpretationExamples.collapse).fiber ≫
      (LocallyFreePolynomialModels.schemeCoefficientFamily.theoryUnit
        (Opposite.op SheafPolynomialQuadraticExamples.base) targetTheory).inv.app SheafInterpretationExamples.quadratic =
      SheafInterpretationExamples.collapse :=
  sheafPolynomialFixedInclusion_state_recovery SheafPolynomialQuadraticExamples.base targetTheory
    SheafInterpretationExamples.collapse

/-- The original nonidentity-basis completion satisfies the separately stated fixed natural polynomial Laws. -/
theorem naturalFixed_separate_laws : NaturalPolynomialFixedData.Laws naturalFixedPrimitive.val :=
  naturalFixedPrimitive.property

/-- A one-vertex actual fixed diagram for the raw identity-equation test. -/
def naturalIdentityFixed : Discrete PUnit ⥤ NaturalModels ℤ targetTheory.obj :=
  (Functor.const (Discrete PUnit)).obj targetModel

/-- This is valid raw primitive data: its proposed identity is the original noninvertible zero H. -/
def wrongNaturalIdentity : NaturalPolynomialFixedData scalars targetTheory
    (𝟭 (Discrete PUnit)) naturalIdentityFixed where
  vertex _ := targetModel
  edge _ := naturalFixedH
  fixedIso _ := Iso.refl _

/-- The separate identity Law rejects that raw packet at the original integral state one. -/
theorem wrongNaturalIdentity_not_laws : ¬ NaturalPolynomialFixedData.Laws wrongNaturalIdentity := by
  intro law
  have h := congrArg (fun H : targetModel ⟶ targetModel =>
    H.val.app ℤ ActualModelExamples.SortName.state (fun _ : Fin 1 => (1 : ℤ)) (0 : Fin 1))
    (law.identity (Discrete.mk PUnit.unit))
  exact zero_ne_one (show (0 : ℤ) = 1 from h)

/-- The nonliteral module-pullback completion satisfies its separate identity, composition and fixed-edge Laws. -/
theorem sheafFixed_separate_laws : SheafPolynomialFixedData.Laws sheafFixedPrimitive.val :=
  sheafFixedPrimitive.property

/-- Each edge is a legitimate primitive identity, but it is supplied against the original fixed noninvertible collapse. -/
def wrongSheafFixedSquare : SheafPolynomialFixedData SheafPolynomialQuadraticExamples.base
    targetTheory (𝟭 WalkingParallelPair) sheafFixedDiagram where
  vertex _ := SheafInterpretationExamples.quadratic
  edge _ := 𝟙 SheafInterpretationExamples.quadratic
  fixedIso i := by cases i <;> exact Iso.refl _

/-- Correct individual primitive maps do not imply the original fixed-edge equation. -/
theorem wrongSheafFixedSquare_not_laws : ¬ SheafPolynomialFixedData.Laws wrongSheafFixedSquare := by
  intro law
  have bad : (𝟙 SheafInterpretationExamples.quadratic : SheafInterpretationExamples.quadratic ⟶
      SheafInterpretationExamples.quadratic) = SheafInterpretationExamples.collapse := by
    simpa only [Category.id_comp, Category.comp_id] using law.fixedNaturality WalkingParallelPairHom.left
  let ev : LocallyFreePolynomialModels SheafPolynomialQuadraticExamples.base targetTheory.obj ⥤
      Model targetTheory.obj := LocallyFreePolynomialModels.evaluate
        (X := SheafPolynomialQuadraticExamples.base) (T := targetTheory.obj)
        SheafPolynomialQuadraticExamples.base (𝟙 SheafPolynomialQuadraticExamples.base)
  have injective : Function.Injective ((ev.map (𝟙 SheafInterpretationExamples.quadratic)).hom.onSort
      ActualModelExamples.SortName.state) := by
    rw [show ev.map (𝟙 SheafInterpretationExamples.quadratic) =
      𝟙 (ev.obj SheafInterpretationExamples.quadratic) from ev.map_id SheafInterpretationExamples.quadratic]
    exact fun _ _ h => h
  rw [bad] at injective
  exact SheafInterpretationExamples.collapse_not_injective injective

end SHIGURE.ConstrainedChanges.PrimitivePolynomialDiagramExamples
