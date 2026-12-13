import Formal.SHIGURE.Part3.ConstrainedChanges.NativeOriginalJointTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModeContexts
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFramedMode
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalFibers
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationContextExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalPolynomialContextFamily
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationLocalDegree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialContextFamily
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalCoherence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationLocalDegreeExamples

/-! # First actual polynomial records in the native conditional fiber

The proper supported context retains the required nonlinear Law, the parameter
constant and both shared carriers. Its existing all-algebra polynomial arrow
is tested as an independent raw native record before the same original Φ is
constructed. A separately supplied doubling map on the same endpoints fails
the translated mix equation. Original integer witnesses remain decorations.

This first-model construction does not assert the framed coefficient/context
comparison, its GL compatibility, or completion of AC06.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.NativePolynomialConditional

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges
open SHIGURE.PolynomialRealizations
open NaturalInterpretationContextExamples

/-- The original supported rich interpretation on the genuinely proper context. -/
abbrev originalInterpretation := proper_supported.restrictedInterpretation

/-- The source retains the original interpreted full model and its proper reduct. -/
abbrev originalSource :=
  (fullSelectedModel.interpretationPullback full_supported.restrictedInterpretation).contextRestrict
    properContext_le_full

/-- The actual polynomial context functor supplies the target sigma object. -/
def actualContextTarget : NaturalModels ℤ (DeclarationContext.Selected.theory properContext) :=
  (ContextFamilies.contextRestrictionFunctor properContext_le_full).obj
    ⟨fun _ => 1, fullSelectedModel⟩

/-- The context functor's whole target is the same original natural model. -/
theorem actualContextTarget_eq : actualContextTarget = ⟨fun _ => 1, properSelectedModel⟩ :=
  ContextFamilies.contextRestrictionFunctor_obj properContext_le_full _

/-- The actual polynomial category carries the original independent all-algebra arrow
into the actual context functor's target, including its full interpretation. -/
def actualPolynomialArrow :
    (⟨fun _ => 1, originalSource⟩ : NaturalModels ℤ (DeclarationContext.Selected.theory properContext)) ⟶
      (interpretationPullbackFunctor originalInterpretation).obj actualContextTarget :=
  naturalChangeHomEquiv originalInterpretation originalSource properSelectedModel properIdentityChange ≫
    (interpretationPullbackFunctor originalInterpretation).map (eqToHom actualContextTarget_eq.symm)

/-- Recovering the original target from the actual context functor retains the full all-algebra arrow. -/
theorem actualPolynomialArrow_original :
    actualPolynomialArrow ≫
        (interpretationPullbackFunctor originalInterpretation).map (eqToHom actualContextTarget_eq) =
      naturalChangeHomEquiv originalInterpretation originalSource properSelectedModel properIdentityChange := by
  simp [actualPolynomialArrow, ← Functor.map_comp]

/-- All raw endpoint structures and state maps carry an independently chosen integer witness. -/
def originalDecorations : NativeRuleRecords.NativeDecorations.{0,0,0} originalInterpretation :=
  ((Functor.const _).obj (Cat.of (Discrete ℤ))).toPseudoFunctor'

/-- The raw comma record is constructed before either endpoint's Law or any primitive equation is tested. -/
def rawRecord (K : Type) [CommRing K] [Algebra ℤ K] (w : ℤ)
    (state : ∀ s, (originalSource.evaluate K).obj.carrier s →
      (properSelectedModel.evaluate K).obj.carrier (originalInterpretation.onSort s)) :
    PrimitiveRecords.Raw originalDecorations :=
  PrimitiveRecords.record originalDecorations
    ⟨⟨(originalSource.evaluate K).obj, (properSelectedModel.evaluate K).obj,
      fun s => asHom (state s)⟩⟩ ⟨w⟩

/-- Reading the independently assembled comma record returns precisely its
original two structures and the supplied sorted functions. -/
private theorem rawRecord_readout (K : Type) [CommRing K] [Algebra ℤ K] (w : ℤ)
    (state : ∀ s, (originalSource.evaluate K).obj.carrier s →
      (properSelectedModel.evaluate K).obj.carrier (originalInterpretation.onSort s)) :
    NativeRuleRecords.rawChange originalInterpretation originalDecorations (rawRecord K w state) =
      ⟨(originalSource.evaluate K).obj, (properSelectedModel.evaluate K).obj, state⟩ := rfl

/-- The original all-algebra primitive arrow supplies its own exact raw state functions. -/
def originalRaw (K : Type) [CommRing K] [Algebra ℤ K] (w : ℤ) : PrimitiveRecords.Raw originalDecorations :=
  rawRecord K w (properIdentityChange.val.app K)

/-- Independent Law and primitive tests accept this same raw polynomial record;
the natural polynomial arrow supplies primitive equations, rather than an answer certificate. -/
def originalRecord (K : Type) [CommRing K] [Algebra ℤ K] (w : ℤ) : NativeConditional.Admitted originalInterpretation
    originalDecorations (fun _ => True) := by
  refine ⟨originalRaw K w, ?_⟩
  change (DeclarationContext.Selected.theory properContext).Holds (originalSource.evaluate K).obj ∧
    (DeclarationContext.Selected.theory properContext).Holds (properSelectedModel.evaluate K).obj ∧ _ ∧ True
  refine ⟨(originalSource.evaluate K).property, (properSelectedModel.evaluate K).property, ?_, trivial⟩
  exact (NativeRuleRecords.rawChange originalInterpretation originalDecorations (originalRaw K w)).preserves_of_hom
    (originalSource.evaluate K).property (properSelectedModel.evaluate K).property
    (properIdentityChange.toModelHom K) (fun _ _ => rfl)

/-- The same generated native Φ recovers the actual polynomial category's whole interpreted model arrow. -/
theorem originalPhi_polynomial (K : Type) [CommRing K] [Algebra ℤ K] (w : ℤ) :
    ((NativeConditional.readout originalInterpretation originalDecorations (fun _ => True)).obj
      (originalRecord K w)).of.hom.fiber =
      (naturalChangeHomEquiv originalInterpretation originalSource properSelectedModel
        properIdentityChange).realModelHom K ≫
          eqToHom (properSelectedModel.interpretationPullback_evaluate originalInterpretation K) := by
  rw [naturalChangeHomEquiv_native]
  apply Model.hom_ext
  intro s x
  rfl

/-- The original polynomial state functions survive the original Φ without losing either shared carrier. -/
theorem originalPhi_state (K : Type) [CommRing K] [Algebra ℤ K] (w : ℤ) (s)
    (x : (originalSource.evaluate K).obj.carrier s) :
    (((NativeConditional.readout originalInterpretation originalDecorations (fun _ => True)).obj
      (originalRecord K w)).of.hom.fiber).hom.onSort s x =
      properIdentityChange.val.app K s x := rfl

/-- Every actual record's entire interpreted model arrow is the original proper-context
restriction of the rich polynomial arrow on every coefficient algebra. -/
theorem originalPhi_whole_context (K : Type) [CommRing K] [Algebra ℤ K] (w : ℤ) :
    ((NativeConditional.readout originalInterpretation originalDecorations (fun _ => True)).obj
      (originalRecord K w)).of.hom.fiber =
      fullIdentityChange.contextModelHom proper_supported full_supported
        properContext_le_full properContext_le_full K := by
  have original :
      ((NativeConditional.readout originalInterpretation originalDecorations (fun _ => True)).obj
        (originalRecord K w)).of.hom.fiber = properIdentityChange.toModelHom K := by
    apply Model.hom_ext
    intro s x
    rfl
  exact original.trans (properIdentityChange_whole_native K)

/-- The nonflat integer-to-characteristic-two test yields another independently admitted
record in the same original native record groupoid, with its original witness retained. -/
def nonflatRecord : NativeConditional.Admitted originalInterpretation
    originalDecorations (fun _ => True) := originalRecord (ZMod 2) 0

/-- The nonflat record's whole native arrow is the proper restriction of the
original rich arrow, while its actual polynomial models satisfy the same two-order square. -/
theorem nonflatRecord_whole_square :
    ((NativeConditional.readout originalInterpretation originalDecorations (fun _ => True)).obj
      nonflatRecord).of.hom.fiber =
        fullIdentityChange.contextModelHom proper_supported full_supported
          properContext_le_full properContext_le_full (ZMod 2) ∧
    ((fullSelectedModel.baseChange NaturalInterpretationDegreeExamples.reductionRingHom).interpretationPullback
        full_supported.restrictedInterpretation).contextRestrict properContext_le_full =
      ((fullSelectedModel.baseChange NaturalInterpretationDegreeExamples.reductionRingHom).contextRestrict
        properContext_le_full).interpretationPullback originalInterpretation :=
  ⟨originalPhi_whole_context (ZMod 2) 0, properSelectedModel_nonflat_square⟩

/-- Doubling is supplied independently on exactly the same raw endpoints, before preservation tests. -/
def doublingRaw (w : ℤ) : PrimitiveRecords.Raw originalDecorations :=
  rawRecord ℤ w (fun _ x j => (2 : ℤ) * x j)

/-- The retained original mix name; its context omits only observation. -/
private def retainedMix : (DeclarationContext.Selected.signature properContext).Total :=
  ⟨ActualModelExamples.Total.mix, by intro impossible; cases impossible⟩

/-- The original state/parameter tuple at two retained named positions. -/
private def mixInput (x p : ℤ) :
    Assignment (originalSource.evaluate ℤ).obj.carrier
      ((DeclarationContext.Selected.signature properContext).totalArity retainedMix).inputs :=
  Assignment.cons (fun _ => x) (Assignment.cons (fun _ => p) Assignment.empty)

/-- The original source's composed rank is one; expose its actual coordinate
without asking numeral typeclass search to normalize the composed rank. -/
private def sourceMixIndex :
    Fin ((((fun _ => 1) ∘ full_supported.restrictedInterpretation.onSort) ∘
      (DeclarationContext.Selected.namesOfLE properContext_le_full).onSort)
      ((DeclarationContext.Selected.signature properContext).totalArity retainedMix).output) :=
  ⟨0, by change 0 < 1; decide⟩

/-- Read the interpreted primitive through its translated total term before
using the existing original-model quartic evaluator. No chosen definedValue
of the native pullback is reduced by computation. -/
private theorem pulled_mix_value (x p : ℤ) :
    (originalInterpretation.pullback.obj (properSelectedModel.evaluate ℤ)).obj.total
      retainedMix (mixInput x p) 0 = (x ^ 2 + p) ^ 2 := by
  have termValue :
      (originalInterpretation.translation.operation (.total retainedMix)).totalValue
        (properSelectedModel.evaluate ℤ).obj
        ((mixInput x p).mapSorts originalInterpretation.onSort) 0 = (x ^ 2 + p) ^ 2 := by
    change mixThenQuantity.totalValue (model.evaluate ℤ).obj
      (Assignment.cons (fun _ => x) (Assignment.cons (fun _ => p) Assignment.empty)) 0 = _
    exact mixThenQuantity_totalValue ℤ _ 0
  have graph := (originalInterpretation.pullback_graph_iff
    (properSelectedModel.evaluate ℤ).obj (properSelectedModel.evaluate ℤ).property
      (.total retainedMix) (mixInput x p)
      ((originalInterpretation.translation.operation (.total retainedMix)).totalValue
        (properSelectedModel.evaluate ℤ).obj
        ((mixInput x p).mapSorts originalInterpretation.onSort))).2
      (Term.evaluates_totalValue (properSelectedModel.evaluate ℤ).obj
        (originalInterpretation.translation.operation (.total retainedMix))
        ((mixInput x p).mapSorts originalInterpretation.onSort))
  have readout := (Structure.graph_total_iff
    (originalInterpretation.pullback.obj (properSelectedModel.evaluate ℤ)).obj
      retainedMix (mixInput x p) _).1 graph
  exact (congrFun readout 0).trans termValue

/-- The original lawful all-algebra arrow reads the source primitive at the
same tuple; its identity state components give the matching quartic value. -/
private theorem source_mix_value (x p : ℤ) :
    (originalSource.evaluate ℤ).obj.total retainedMix (mixInput x p) sourceMixIndex = (x ^ 2 + p) ^ 2 := by
  have components : (properIdentityChange.toModelHom ℤ).hom.onSort =
      (fun _ x => x) := rfl
  have comm := congrFun
    ((properIdentityChange.toModelHom ℤ).hom.total_comm retainedMix (mixInput x p)) sourceMixIndex
  have mapped : Assignment.map (fun _ x => x) (mixInput x p) = mixInput x p := by
    apply Assignment.ext
    intro s i
    rfl
  rw [components, mapped] at comm
  change (originalSource.evaluate ℤ).obj.total retainedMix (mixInput x p) sourceMixIndex =
    (originalInterpretation.pullback.obj (properSelectedModel.evaluate ℤ)).obj.total
      retainedMix (mixInput x p) 0 at comm
  exact comm.trans (pulled_mix_value x p)

/-- The same required mix translation rejects doubling: at state one and parameter zero
its two preservation sides are respectively two and sixteen. -/
theorem doubling_not_preserves (w : ℤ) :
    ¬ (NativeRuleRecords.rawChange originalInterpretation originalDecorations
      (doublingRaw w)).rawPrimitivePreserves := by
  intro preserves
  let literal : RawNativeChange originalInterpretation :=
    ⟨(originalSource.evaluate ℤ).obj, (properSelectedModel.evaluate ℤ).obj,
      fun _ x j => (2 : ℤ) * x j⟩
  have rawEq : NativeRuleRecords.rawChange originalInterpretation originalDecorations
      (doublingRaw w) = literal :=
    rawRecord_readout ℤ w (fun _ x j => (2 : ℤ) * x j)
  have literalPreserves : literal.rawPrimitivePreserves := rawEq ▸ preserves
  let h := literal.actualModelHom
    (originalSource.evaluate ℤ).property (properSelectedModel.evaluate ℤ).property literalPreserves
  have components : h.hom.onSort = literal.f := rfl
  have comm := congrFun (h.hom.total_comm retainedMix (mixInput 1 0)) 0
  rw [components] at comm
  dsimp only [literal] at comm
  have doubledInput :
      Assignment.map
        (fun s (x : (originalSource.evaluate ℤ).obj.carrier s) j => (2 : ℤ) * x j)
        (mixInput 1 0) = mixInput 2 0 := by
    apply Assignment.ext
    intro s i
    funext j
    cases i with
    | here => norm_num [mixInput, Assignment.map, Assignment.cons]
    | there i =>
      cases i with
      | here => norm_num [mixInput, Assignment.map, Assignment.cons]
      | there i => cases i
  have mapTotal := congrArg
    (fun xs : Assignment
        (originalInterpretation.pullback.obj (properSelectedModel.evaluate ℤ)).obj.carrier
        ((DeclarationContext.Selected.signature properContext).totalArity retainedMix).inputs =>
      (originalInterpretation.pullback.obj (properSelectedModel.evaluate ℤ)).obj.total
        retainedMix xs (0 : Fin 1)) doubledInput
  have numeric := comm.trans mapTotal
  change (2 : ℤ) * (originalSource.evaluate ℤ).obj.total retainedMix (mixInput 1 0) sourceMixIndex =
    (originalInterpretation.pullback.obj (properSelectedModel.evaluate ℤ)).obj.total
      retainedMix (mixInput 2 0) 0 at numeric
  rw [source_mix_value, pulled_mix_value] at numeric
  norm_num at numeric

/-- The original independent admissibility predicate rejects that raw map for every original witness. -/
theorem doubling_not_admitted (w : ℤ) :
    ¬ PrimitiveRecords.Q
      (NativeRuleRecords.tests originalInterpretation originalDecorations (fun _ => True))
      (doublingRaw w) := by
  intro admitted
  exact doubling_not_preserves w admitted.2.2.1

/-- Every original witness comparison remains visible in the admitted record groupoid. -/
def originalWitness : NativeConditional.Admitted originalInterpretation
    originalDecorations (fun _ => True) ⥤ Discrete ℤ where
  obj x := x.obj.of.fiber
  map γ := γ.hom.iso.hom.fiber
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Either specified endpoint is fixed using the same generated original record. -/
def fixed (side : EndpointChoice) : ModelGroupoid TotalModel :=
  ((NativeConditional.readout originalInterpretation originalDecorations (fun _ => True)) ⋙
    side.functor TotalModel).obj (originalRecord ℤ 0)

/-- Evaluation reads the retained original witness after fixing either complete endpoint identification. -/
def evaluation (side : EndpointChoice) :
    NativeConditional.Endpoint originalInterpretation originalDecorations (fun _ => True)
      side (fixed side) ⥤ Discrete ℤ :=
  CategoricalPullback.π₁ _ _ ⋙ originalWitness

/-- The original zero witness gives a conditional solution at either endpoint. -/
def accepted (side : EndpointChoice) :
    NativeConditional.Solutions originalInterpretation originalDecorations (fun _ => True)
      side (fixed side) (evaluation side) ({0} : Set ℤ) :=
  NativeConditional.solution originalInterpretation originalDecorations (fun _ => True)
    side (fixed side) (evaluation side) ({0} : Set ℤ)
      (originalRecord ℤ 0) (Iso.refl _) ⟨0, rfl⟩ rfl

/-- Conditional solutions still contain the exact original lawful record and its polynomial state. -/
theorem accepted_record (side : EndpointChoice) : (accepted side).fst.fst = originalRecord ℤ 0 := rfl

/-- Changing the independent witness retains lawful endpoints but fails the specified evaluation condition. -/
theorem witness_one_rejected (side : EndpointChoice) :
    ((evaluation side).obj
      (endpointFiberObj _ (fixed side) (originalRecord ℤ 1) (Iso.refl _))).as ∉ ({0} : Set ℤ) := by
  change (1 : ℤ) ∉ ({0} : Set ℤ)
  norm_num

/-- This original record uses a proper supported context with a nonflat coefficient map;
the independently specified shared zero reduct is accepted and the wrong constant-one reduct is rejected. -/
theorem proper_fixed_nonflat_gate :
    properContext ≠ DeclarationContext.full presentation ∧
    ¬ Module.Flat ℤ (ZMod 2) ∧
    FixedPolynomialReduct properFixedNames selectedFixedRanks properSelectedModel.val (fixedNatural 0) ∧
    ¬ FixedPolynomialReduct properFixedNames selectedFixedRanks properSelectedModel.val (fixedNatural 1) :=
  ⟨properContext_ne_full, NaturalInterpretationDegreeExamples.reductionRingHom_not_flat,
    properSelectedModel_fixed_zero, properSelectedModel_not_fixed_one⟩

/-- The separate sheaf term-weight input admits the exact degree-four nonlinear interpretation
and rejects degree two, before any framed conditional comparison is claimed. -/
theorem sheaf_degree_gate :
    SheafTranslationDegreeAt NaturalInterpretationDegreeExamples.interpretation
      SheafInterpretationExamples.quadratic (SheafInterpretationExamples.unaryBounds 4) ∧
    ¬ SheafTranslationDegreeAt NaturalInterpretationDegreeExamples.interpretation
      SheafInterpretationExamples.quadratic (SheafInterpretationExamples.unaryBounds 2) :=
  ⟨SheafInterpretationExamples.unaryInterpretation_four_of_termWeight,
    SheafInterpretationExamples.unaryInterpretation_not_exact_two⟩

namespace SheafNative

open AlgebraicGeometry LocallyFreePolynomialModels SheafPolynomialQuadraticExamples

/-- Independent integer decorations on every raw native sheaf-test record. -/
private def witnesses {S T : Theory} (i : Interpretation S T) :
    NativeRuleRecords.NativeDecorations.{0,0,0} i :=
  ((Functor.const _).obj (Cat.of (Discrete ℤ))).toPseudoFunctor'

/-- A raw test records the actual endpoint structures and independently supplied
sorted functions before either native Law or primitive preservation is tested. -/
private def raw {S T : Theory} (i : Interpretation S T) (A : Model S) (B : Model T)
    (state : ∀ s, A.obj.carrier s → B.obj.carrier (i.onSort s)) (w : ℤ) :
    PrimitiveRecords.Raw (witnesses i) :=
  PrimitiveRecords.record (witnesses i)
    ⟨⟨A.obj, B.obj, fun s => asHom (state s)⟩⟩ ⟨w⟩

/-- Existing original model maps discharge the original raw graph tests;
the raw universe and independent predicate are unchanged. -/
private def admitted {S T : Theory} (i : Interpretation S T) (A : Model S) (B : Model T)
    (h : A ⟶ i.pullback.obj B) (w : ℤ) :
    NativeConditional.Admitted i (witnesses i) (fun _ => True) := by
  refine ⟨raw i A B h.hom.onSort w, ?_⟩
  change S.Holds A.obj ∧ T.Holds B.obj ∧ _ ∧ True
  refine ⟨A.property, B.property, ?_, trivial⟩
  exact (NativeRuleRecords.rawChange i (witnesses i) (raw i A B h.hom.onSort w)).preserves_of_hom
    A.property B.property h (fun _ _ => rfl)

/-- The generated original Φ reads the entire same native interpreted map. -/
private theorem admitted_Phi {S T : Theory} (i : Interpretation S T) (A : Model S) (B : Model T)
    (h : A ⟶ i.pullback.obj B) (w : ℤ) :
    ((NativeConditional.readout i (witnesses i) (fun _ => True)).obj
      (admitted i A B h w)).of.hom.fiber = h := by
  apply Model.hom_ext
  intro s x
  rfl

/-- The existing bounded all-test collapse is an actual arrow in the degree-free sheaf category. -/
def actualCollapse :=
  boundedChangeHomEquiv (Interpretation.identity ActualModelExamples.theory)
    quadraticModel quadraticModel collapseChange

/-- Every original scheme-valued test produces a raw-tested lawful record from
that same actual polynomial arrow and retains the independent original witness. -/
def record (Y : Scheme) (g : Y ⟶ base) (w : ℤ) :
    NativeConditional.Admitted (Interpretation.identity ActualModelExamples.theory)
      (witnesses (Interpretation.identity ActualModelExamples.theory)) (fun _ => True) :=
  admitted (Interpretation.identity ActualModelExamples.theory)
    (quadraticModel.toModel Y g) (quadraticModel.toModel Y g)
    (interpretedNativeHom (Interpretation.identity ActualModelExamples.theory) actualCollapse Y g) w

/-- All original witness comparisons survive the lawful native record test. -/
private def witnessReadout {S T : Theory} (i : Interpretation S T) :
    NativeConditional.Admitted i (witnesses i) (fun _ => True) ⥤ Discrete ℤ where
  obj c := c.obj.of.fiber
  map γ := γ.hom.iso.hom.fiber
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Fix either actual endpoint of the same original all-test collapse record. -/
def fixed (Y : Scheme) (g : Y ⟶ base) (side : EndpointChoice) : ModelGroupoid TotalModel :=
  ((NativeConditional.readout (Interpretation.identity ActualModelExamples.theory)
    (witnesses (Interpretation.identity ActualModelExamples.theory)) (fun _ => True)) ⋙
      side.functor TotalModel).obj (record Y g 0)

/-- The full fixed identification is retained while the original witness is evaluated. -/
def evaluation (Y : Scheme) (g : Y ⟶ base) (side : EndpointChoice) :
    NativeConditional.Endpoint (Interpretation.identity ActualModelExamples.theory)
      (witnesses (Interpretation.identity ActualModelExamples.theory)) (fun _ => True)
      side (fixed Y g side) ⥤ Discrete ℤ :=
  CategoricalPullback.π₁ _ _ ⋙ witnessReadout (Interpretation.identity ActualModelExamples.theory)

/-- Every original scheme test has its actual source/target-fixed conditional
solution, containing the unchanged native record and original zero witness. -/
def accepted (Y : Scheme) (g : Y ⟶ base) (side : EndpointChoice) :
    NativeConditional.Solutions (Interpretation.identity ActualModelExamples.theory)
      (witnesses (Interpretation.identity ActualModelExamples.theory)) (fun _ => True)
      side (fixed Y g side) (evaluation Y g side) ({0} : Set ℤ) :=
  NativeConditional.solution (Interpretation.identity ActualModelExamples.theory)
    (witnesses (Interpretation.identity ActualModelExamples.theory)) (fun _ => True)
    side (fixed Y g side) (evaluation Y g side) ({0} : Set ℤ)
    (record Y g 0) (Iso.refl _) ⟨0, rfl⟩ rfl

/-- Reading the actual sheaf conditional solution returns the same original record. -/
theorem accepted_record (Y : Scheme) (g : Y ⟶ base) (side : EndpointChoice) :
    (accepted Y g side).fst.fst = record Y g 0 := rfl

/-- The whole native record readout is exactly the original bounded interpretation
comparison on every test; neither endpoint Law nor a state component is forgotten. -/
theorem record_Phi (Y : Scheme) (g : Y ⟶ base) (w : ℤ) :
    ((NativeConditional.readout (Interpretation.identity ActualModelExamples.theory)
      (witnesses (Interpretation.identity ActualModelExamples.theory)) (fun _ => True)).obj
        (record Y g w)).of.hom.fiber =
      PrimitiveModelMap.modelHomEquiv (Interpretation.identity ActualModelExamples.theory)
        (quadraticModel.toModel Y g) (quadraticModel.toModel Y g)
        (collapseChange.toPrimitiveChange Y g).comparison := by
  trans interpretedNativeHom (Interpretation.identity ActualModelExamples.theory) actualCollapse Y g
  · exact admitted_Phi (Interpretation.identity ActualModelExamples.theory)
      (quadraticModel.toModel Y g) (quadraticModel.toModel Y g)
      (interpretedNativeHom (Interpretation.identity ActualModelExamples.theory) actualCollapse Y g) w
  · have native := boundedChangeHomEquiv_native
      (Interpretation.identity ActualModelExamples.theory) quadraticModel quadraticModel collapseChange Y g
    apply Model.hom_ext
    intro s x
    have value := congrArg (fun h => h.hom.onSort s x) native
    simpa only [Model.comp_apply, Model.eqToHom_apply] using value

/-- Both independent shared carriers are fixed by the same original Φ even
though the state map of this actual collapse is noninjective. -/
theorem record_shared (Y : Scheme) (g : Y ⟶ base) (w : ℤ) (x : ModulePoint line g) :
    (((NativeConditional.readout (Interpretation.identity ActualModelExamples.theory)
      (witnesses (Interpretation.identity ActualModelExamples.theory)) (fun _ => True)).obj
      (record Y g w)).of.hom.fiber).hom.onSort .parameter x = x ∧
    (((NativeConditional.readout (Interpretation.identity ActualModelExamples.theory)
      (witnesses (Interpretation.identity ActualModelExamples.theory)) (fun _ => True)).obj
      (record Y g w)).of.hom.fiber).hom.onSort .value x = x := by
  have native := admitted_Phi (Interpretation.identity ActualModelExamples.theory)
    (quadraticModel.toModel Y g) (quadraticModel.toModel Y g)
    (interpretedNativeHom (Interpretation.identity ActualModelExamples.theory) actualCollapse Y g) w
  constructor
  · refine (congrArg (fun h => h.hom.onSort .parameter x) native).trans ?_
    change x ≫ (Scheme.Modules.pullback g).map (collapseChange.onSort .parameter) = x
    rw [collapseChange_parameter, CategoryTheory.Functor.map_id, Category.comp_id]
  · refine (congrArg (fun h => h.hom.onSort .value x) native).trans ?_
    change x ≫ (Scheme.Modules.pullback g).map (collapseChange.onSort .value) = x
    rw [collapseChange_value, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The independent rectangular family is recorded before any preservation test,
retaining its original source and rank-two target. -/
def rectangularRaw (Y : Scheme) (g : Y ⟶ base) (w : ℤ) :=
  raw (Interpretation.identity ActualModelExamples.theory)
    (quadraticModel.toModel Y g) ((SheafPolynomialBasicExamples.rectangularTarget base).toModel Y g)
    (SheafPolynomialPreservationExamples.rectangularRawMaps.eval Y g) w

/-- No all-test admissibility proof exists for the independent rectangular raw
maps, although their two shared sheaf components remain literal identities. -/
theorem rectangular_not_admitted (w : ℤ) :
    ¬ ∀ (Y : Scheme) (g : Y ⟶ base),
      PrimitiveRecords.Q
        (NativeRuleRecords.tests (Interpretation.identity ActualModelExamples.theory)
          (witnesses (Interpretation.identity ActualModelExamples.theory)) (fun _ => True))
        (rectangularRaw Y g w) := by
  intro tested
  apply SheafPolynomialPreservationExamples.rectangularRawMaps_not_preserves
  intro Y g
  apply (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
  have hp := (tested Y g).2.2.1
  refine ⟨(NativeRuleRecords.rawChange (Interpretation.identity ActualModelExamples.theory)
    (witnesses (Interpretation.identity ActualModelExamples.theory))
      (rectangularRaw Y g w)).actualModelHom
        (quadraticModel.toModel Y g).property
        ((SheafPolynomialBasicExamples.rectangularTarget base).toModel Y g).property hp, ?_⟩
  intro s x
  rfl

/-- The genuine nonflat coefficient morphism is a test of the same sheaf record. -/
def nonflatMap : Spec (.of (ZMod 2)) ⟶ base :=
  Spec.map (CommRingCat.ofHom NaturalInterpretationDegreeExamples.reductionRingHom)

/-- The nonflat scheme test retains the same native record and its original witness. -/
def nonflatRecord := record (Spec (.of (ZMod 2))) nonflatMap 0

/-- Actual proper-context functor maps yield original raw-tested native records
on every test scheme; the context functor is fixed internally. -/
def contextRecord {X : Scheme}
    {A B : LocallyFreePolynomialModels X (DeclarationContext.Selected.theory
      (DeclarationContext.full presentation))} (H : A ⟶ B)
    (Y : Scheme) (g : Y ⟶ X) (w : ℤ) :
    NativeConditional.Admitted
      (Interpretation.identity (DeclarationContext.Selected.theory properContext))
      (witnesses (Interpretation.identity (DeclarationContext.Selected.theory properContext)))
      (fun _ => True) :=
  let F := SheafContextFamilies.contextRestrictionFunctor (X := X) properContext_le_full
  admitted (Interpretation.identity (DeclarationContext.Selected.theory properContext))
    ((F.obj A).toModel Y g) ((F.obj B).toModel Y g)
    ((F.map H).toNativeModelHom Y g ≫ primitiveIdentityModelHom ((F.obj B).toModel Y g)) w

/-- The same generated original Φ reads all components of the actual proper
context restriction, including its literal original selected-name state maps. -/
theorem contextRecord_state {X : Scheme}
    {A B : LocallyFreePolynomialModels X (DeclarationContext.Selected.theory
      (DeclarationContext.full presentation))} (H : A ⟶ B)
    (Y : Scheme) (g : Y ⟶ X) (w : ℤ)
    (s : (DeclarationContext.Selected.signature properContext).SortType)
    (x : (((SheafContextFamilies.contextRestrictionFunctor (X := X) properContext_le_full).obj A).toModel Y g).obj.carrier s) :
    (((NativeConditional.readout
      (Interpretation.identity (DeclarationContext.Selected.theory properContext))
      (witnesses (Interpretation.identity (DeclarationContext.Selected.theory properContext)))
      (fun _ => True)).obj (contextRecord H Y g w)).of.hom.fiber).hom.onSort s x =
      x ≫ (Scheme.Modules.pullback g).map
        (H.onSort ((DeclarationContext.Selected.namesOfLE properContext_le_full).onSort s)) := by
  let F := SheafContextFamilies.contextRestrictionFunctor (X := X) properContext_le_full
  have native := admitted_Phi
    (Interpretation.identity (DeclarationContext.Selected.theory properContext))
    ((F.obj A).toModel Y g) ((F.obj B).toModel Y g)
    ((F.map H).toNativeModelHom Y g ≫ primitiveIdentityModelHom ((F.obj B).toModel Y g)) w
  refine (congrArg (fun h => h.hom.onSort s x) native).trans ?_
  simp only [Model.comp_apply, primitiveIdentityModelHom_apply, Hom.toNativeModelHom_apply]
  dsimp only [F]
  exact congrArg (fun m => x ≫ (Scheme.Modules.pullback g).map m)
    (SheafContextFamilies.contextRestrictionFunctor_map_onSort properContext_le_full H s)

/-- The actual nonflat coefficient/context square holds on the entire original
native record, before applying Φ, for all test schemes and original witnesses. -/
theorem context_nonflat_record_square
    {A B : LocallyFreePolynomialModels base (DeclarationContext.Selected.theory
      (DeclarationContext.full presentation))} (H : A ⟶ B)
    (Y : Scheme) (g : Y ⟶ Spec (.of (ZMod 2))) (w : ℤ) :
    let recordAt := fun F :
        LocallyFreePolynomialModels base (DeclarationContext.Selected.theory
          (DeclarationContext.full presentation)) ⥤
        LocallyFreePolynomialModels (Spec (.of (ZMod 2)))
          (DeclarationContext.Selected.theory properContext) =>
      admitted (Interpretation.identity (DeclarationContext.Selected.theory properContext))
        ((F.obj A).toModel Y g) ((F.obj B).toModel Y g)
        ((F.map H).toNativeModelHom Y g ≫ primitiveIdentityModelHom ((F.obj B).toModel Y g)) w
    recordAt (SheafContextFamilies.contextRestrictionFunctor properContext_le_full ⋙ pullbackFunctor nonflatMap) =
      recordAt (pullbackFunctor nonflatMap ⋙ SheafContextFamilies.contextRestrictionFunctor properContext_le_full) := by
  dsimp only
  exact congrArg
    (fun F :
      LocallyFreePolynomialModels base (DeclarationContext.Selected.theory
        (DeclarationContext.full presentation)) ⥤
      LocallyFreePolynomialModels (Spec (.of (ZMod 2)))
        (DeclarationContext.Selected.theory properContext) =>
      admitted (Interpretation.identity (DeclarationContext.Selected.theory properContext))
        ((F.obj A).toModel Y g) ((F.obj B).toModel Y g)
        ((F.map H).toNativeModelHom Y g ≫ primitiveIdentityModelHom ((F.obj B).toModel Y g)) w)
    (SheafContextFamilies.contextRestriction_scheme_square properContext_le_full nonflatMap)

end SheafNative

end SHIGURE.ConstrainedChanges.NativePolynomialConditional

namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open CategoryTheory CategoryTheory.Bicategory SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor SHIGURE.PolynomialRealizations
open SheafContextFamilies LocallyFreePolynomialModels
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe pj ph pu
universe nr nrh no noh

variable {J : Type pj} [Category.{ph} J] (D : SetTheory.ChosenInterpretations.{pu} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily}

/-- Equalities between the same four abstract Cat arrows determine their
native modification whenever the four original naturality cells are the
owning equality transports. The proof is performed before concrete rows occur. -/
private def polynomialContextSquareByEqualities
    {K : Type nr} [Category.{nrh} K]
    {F₀ F₁ F₂ F₃ : TheorySemantics.{nr,nrh,no,noh} K}
    (t : F₀ ⟶ F₁) (q : F₁ ⟶ F₃) (p : F₀ ⟶ F₂) (v : F₂ ⟶ F₃)
    (square : ∀ i, t.app i ≫ q.app i = p.app i ≫ v.app i)
    (tEq : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      F₀.map h ≫ t.app m = t.app i ≫ F₁.map h)
    (qEq : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      F₁.map h ≫ q.app m = q.app i ≫ F₃.map h)
    (pEq : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      F₀.map h ≫ p.app m = p.app i ≫ F₂.map h)
    (vEq : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      F₂.map h ≫ v.app m = v.app i ≫ F₃.map h)
    (tRead : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      (t.naturality h).hom = eqToHom (tEq h))
    (qRead : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      (q.naturality h).hom = eqToHom (qEq h))
    (pRead : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      (p.naturality h).hom = eqToHom (pEq h))
    (vRead : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      (v.naturality h).hom = eqToHom (vEq h)) : t ≫ q ≅ p ≫ v :=
  Pseudofunctor.StrongTrans.isoMk (fun i => eqToIso (square i)) (by
    intro i m h
    simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      tRead, qRead, pRead, vRead, Strict.associator_eqToIso,
      eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])

/-- The native context arrow is the same actual chosen-context transformation
on every independent locally free model and every original sheaf Hom. -/
def polynomialNativeContext (inside : U ≤ V) (X : AlgebraicGeometry.Scheme.{pu}ᵒᵖ) :
    (chosenCoefficientFamily D V).obj ⟨X⟩ ⟶ (chosenCoefficientFamily D U).obj ⟨X⟩ :=
  (chosenContextFamily D X.unop).map (homOfLE inside).op.toLoc

/-- The original scheme/context functor square supplies the entire native
modification, retaining the same supported representative at each original index. -/
def polynomialContextScalarModification (inside : U ≤ V)
    {X Y : AlgebraicGeometry.Scheme.{pu}ᵒᵖ} (f : X ⟶ Y) :
    polynomialNativeContext D inside X ≫ (chosenCoefficientFamily D U).map f.toLoc ≅
      (chosenCoefficientFamily D V).map f.toLoc ≫ polynomialNativeContext D inside Y :=
  polynomialContextSquareByEqualities
    (polynomialNativeContext D inside X) ((chosenCoefficientFamily D U).map f.toLoc)
    ((chosenCoefficientFamily D V).map f.toLoc) (polynomialNativeContext D inside Y)
    (fun i => Cat.ext
      (polynomialChosenModeContextChange_scheme_square D inside X.unop f.unop i.as.unop))
    (fun {_ _} h => (chosenContextRows D X.unop).square (homOfLE inside).op h.as)
    (fun {_ _} h => (schemeRows.reindex (ContextFamilies.chosenTheory D U).op).square f h.as)
    (fun {_ _} h => (schemeRows.reindex (ContextFamilies.chosenTheory D V).op).square f h.as)
    (fun {_ _} h => (chosenContextRows D Y.unop).square (homOfLE inside).op h.as)
    (by intro i m h; rfl) (by intro i m h; rfl)
    (by intro i m h; rfl) (by intro i m h; rfl)

/-- The actual total functor is exactly the original G3 whole-mode context
restriction; no new model category or state action is introduced. -/
theorem polynomialNativeContext_total (inside : U ≤ V) (X : AlgebraicGeometry.Scheme.{pu}ᵒᵖ) :
    CoGrothendieck.map (polynomialNativeContext D inside X) =
      polynomialChosenModeContextChange D inside X.unop := rfl

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport

namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open CategoryTheory CategoryTheory.Bicategory SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor SHIGURE.PolynomialRealizations
open SheafContextFamilies LocallyFreePolynomialModels
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe pj ph pu
variable {J : Type pj} [Category.{ph} J] (D : SetTheory.ChosenInterpretations.{pu} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily}

/-- Reuse G3's original scheme unit at every original selected theory.
Only the existing component-to-whole constructor is applied here. -/
theorem polynomialContextNativeUnit (inside : U ≤ V) (X : AlgebraicGeometry.Scheme.{pu}ᵒᵖ) :
    NativeUnitSquare (polynomialNativeContext D inside X)
      ((chosenCoefficientFamily D V).map (𝟙 X).toLoc)
      ((chosenCoefficientFamily D U).map (𝟙 X).toLoc)
      ((chosenCoefficientFamily D V).mapId ⟨X⟩)
      ((chosenCoefficientFamily D U).mapId ⟨X⟩)
      (polynomialContextScalarModification D inside (𝟙 X)) := by
  apply nativeUnitSquareOfComponents
  intro i
  have unitV := assembledUnitHom
    (schemeRows.reindex (ContextFamilies.chosenTheory D V).op)
    (schemeRows.reindex_unitNatural (ContextFamilies.chosenTheory D V).op scheme_unit_natural)
    (schemeRows.reindex_compNatural (ContextFamilies.chosenTheory D V).op scheme_comp_natural) X i
  have unitU := assembledUnitHom
    (schemeRows.reindex (ContextFamilies.chosenTheory D U).op)
    (schemeRows.reindex_unitNatural (ContextFamilies.chosenTheory D U).op scheme_unit_natural)
    (schemeRows.reindex_compNatural (ContextFamilies.chosenTheory D U).op scheme_comp_natural) X i
  have cell : (polynomialContextScalarModification D inside (𝟙 X)).hom.as.app i =
      eqToHom (schemeRows.square (𝟙 X)
        ((ContextFamilies.contextTheory (D.presentation i.as.unop)).map
          (homOfLE (inside i.as.unop))).op) := rfl
  have original := catNativeUnitFromSquare
    (schemeRows.pull X ((ContextFamilies.contextTheory (D.presentation i.as.unop)).map
      (homOfLE (inside i.as.unop))).op)
    ((schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).map (𝟙 X).toLoc)
    ((schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).map (𝟙 X).toLoc)
    ((schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).mapId ⟨X⟩)
    ((schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).mapId ⟨X⟩)
    (schemeRows.square (𝟙 X) ((ContextFamilies.contextTheory (D.presentation i.as.unop)).map
      (homOfLE (inside i.as.unop))).op)
    (polynomialChosenModeContextChange_scheme_unit D inside X.unop i.as.unop)
  simpa only [NativeUnitComponent, unitV, unitU, cell] using original

/-- Read the same modification before specializing the coefficient arrow. -/
private theorem polynomialContextScalarComponentEq (inside : U ≤ V)
    {X Y : AlgebraicGeometry.Scheme.{pu}ᵒᵖ} (f : X ⟶ Y) (i : LocallyDiscrete Jᵒᵖ) :
    (polynomialContextScalarModification D inside f).hom.as.app i =
      eqToHom (schemeRows.square f
        ((ContextFamilies.contextTheory (D.presentation i.as.unop)).map
          (homOfLE (inside i.as.unop))).op) := rfl

/-- Reuse G3's arbitrary-scheme native tower at every original selected theory.
The same existing component assembly retains the actual inverse compositors. -/
theorem polynomialContextNativeTower (inside : U ≤ V)
    {X Y Z : AlgebraicGeometry.Scheme.{pu}ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    NativeTowerSquare (polynomialNativeContext D inside X)
      (polynomialNativeContext D inside Y) (polynomialNativeContext D inside Z)
      ((chosenCoefficientFamily D V).map f.toLoc) ((chosenCoefficientFamily D V).map g.toLoc)
      ((chosenCoefficientFamily D V).map (f ≫ g).toLoc)
      ((chosenCoefficientFamily D U).map f.toLoc) ((chosenCoefficientFamily D U).map g.toLoc)
      ((chosenCoefficientFamily D U).map (f ≫ g).toLoc)
      ((chosenCoefficientFamily D V).mapComp f.toLoc g.toLoc).symm
      ((chosenCoefficientFamily D U).mapComp f.toLoc g.toLoc).symm
      (polynomialContextScalarModification D inside f)
      (polynomialContextScalarModification D inside g)
      (polynomialContextScalarModification D inside (f ≫ g)) := by
  apply nativeTowerSquareOfComponents
  intro i
  have towerV := assembledCompInvHom
    (schemeRows.reindex (ContextFamilies.chosenTheory D V).op)
    (schemeRows.reindex_unitNatural (ContextFamilies.chosenTheory D V).op scheme_unit_natural)
    (schemeRows.reindex_compNatural (ContextFamilies.chosenTheory D V).op scheme_comp_natural) f g i
  have towerU := assembledCompInvHom
    (schemeRows.reindex (ContextFamilies.chosenTheory D U).op)
    (schemeRows.reindex_unitNatural (ContextFamilies.chosenTheory D U).op scheme_unit_natural)
    (schemeRows.reindex_compNatural (ContextFamilies.chosenTheory D U).op scheme_comp_natural) f g i
  have cellF := polynomialContextScalarComponentEq D inside f i
  have cellG := polynomialContextScalarComponentEq D inside g i
  have cellFG := polynomialContextScalarComponentEq D inside (f ≫ g) i
  let a := ((ContextFamilies.contextTheory (D.presentation i.as.unop)).map
    (homOfLE (inside i.as.unop))).op
  have original := @catNativeTowerFromSquare
    (A₀ := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).obj ⟨X⟩)
    (A₁ := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).obj ⟨Y⟩)
    (A₂ := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).obj ⟨Z⟩)
    (B₀ := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).obj ⟨X⟩)
    (B₁ := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).obj ⟨Y⟩)
    (B₂ := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).obj ⟨Z⟩)
    (t₀ := schemeRows.pull X a)
    (t₁ := schemeRows.pull Y a)
    (t₂ := schemeRows.pull Z a)
    (p₀ := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).map f.toLoc)
    (p₁ := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).map g.toLoc)
    (p₂ := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).map (f ≫ g).toLoc)
    (q₀ := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).map f.toLoc)
    (q₁ := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).map g.toLoc)
    (q₂ := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).map (f ≫ g).toLoc)
    (e₀ := schemeRows.square f a)
    (e₁ := schemeRows.square g a)
    (e₂ := schemeRows.square (f ≫ g) a)
    (σV := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).mapComp f.toLoc g.toLoc)
    (σU := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).mapComp f.toLoc g.toLoc)
    (composite := schemeRows.comp_square f g a)
    (original := polynomialChosenModeContextChange_scheme_tower D inside X.unop f.unop g.unop i.as.unop)
  simpa only [NativeTowerComponent, towerV, towerU, cellF, cellG, cellFG, a] using original

/-- Original supported interpretations and context inclusions generate the
whole polynomial coefficient/context comparison, without a family or coherence input. -/
def polynomialContextJointComparison (inside : U ≤ V) :
    FamilyComparison (totalCoefficientFamily (chosenCoefficientFamily D V))
      (totalCoefficientFamily (chosenCoefficientFamily D U)) :=
  nativeContextJointComparison (chosenCoefficientFamily D V) (chosenCoefficientFamily D U)
    (polynomialNativeContext D inside)
    (fun f => polynomialContextScalarModification D inside f)
    (polynomialContextNativeUnit D inside)
    (fun f g => polynomialContextNativeTower D inside f g)

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport

namespace SHIGURE.ConstrainedChanges.NativePolynomialConditional.RawFramed

open CategoryTheory AlgebraicGeometry SHIGURE.PolynomialRealizations

universe ru
variable {R : Type ru} [CommRing R] {S T : Theory.{ru}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
  (A : SheafPolynomialModel (Spec (.of R)) S m d.toSheaf)
  (B : SheafPolynomialModel (Spec (.of R)) T n e.toSheaf)
  (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
  (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n t) ≅ B.str.carrier t)
  (i : Interpretation S T)

/-- The original raw all-algebra linear state and only its primitive equations
generate the same actual mode Hom through the completed G3 all-H equivalence.
The independent endpoint models and their original frames are retained. -/
def specRawModeHom
    (state : NaturalLinearStateFamily R i.onSort m n)
    (preserves : LinearPreservesAll i (SheafPolynomialModel.toSpecNaturalModel d A source)
      (SheafPolynomialModel.toSpecNaturalModel e B target) state) :
    LocallyFreePolynomialModels.ofBounded A ⟶
      (LocallyFreePolynomialModels.ofBounded B).interpretationPullback i :=
  (specFramedModeHomEquiv d e A B source target i).symm
    (naturalChangeHomEquiv i (SheafPolynomialModel.toSpecNaturalModel d A source)
      (SheafPolynomialModel.toSpecNaturalModel e B target) ⟨state, preserves⟩)

/-- Reading the generated actual Hom returns the whole original state family,
on every coefficient algebra; no coordinate or original shared carrier is lost. -/
theorem specRawModeHom_readout
    (state : NaturalLinearStateFamily R i.onSort m n)
    (preserves : LinearPreservesAll i (SheafPolynomialModel.toSpecNaturalModel d A source)
      (SheafPolynomialModel.toSpecNaturalModel e B target) state) :
    (specFramedModeHomEquiv d e A B source target i
      (specRawModeHom d e A B source target i state preserves)).val = state := by
  simp only [specRawModeHom, Equiv.apply_symm_apply, naturalChangeHomEquiv_val]

/-- Every independent actual Hom is recovered from its original raw state
and primitive equations, rather than defining the semantic side as an image. -/
theorem specRawModeHom_all
    (H : LocallyFreePolynomialModels.ofBounded A ⟶
      (LocallyFreePolynomialModels.ofBounded B).interpretationPullback i) :
    ∃ (state : NaturalLinearStateFamily R i.onSort m n)
      (preserves : LinearPreservesAll i (SheafPolynomialModel.toSpecNaturalModel d A source)
        (SheafPolynomialModel.toSpecNaturalModel e B target) state),
      specRawModeHom d e A B source target i state preserves = H := by
  let raw := (naturalChangeHomEquiv i (SheafPolynomialModel.toSpecNaturalModel d A source)
    (SheafPolynomialModel.toSpecNaturalModel e B target)).symm
      (specFramedModeHomEquiv d e A B source target i H)
  refine ⟨raw.val, raw.property, ?_⟩
  change (specFramedModeHomEquiv d e A B source target i).symm
    (naturalChangeHomEquiv i (SheafPolynomialModel.toSpecNaturalModel d A source)
      (SheafPolynomialModel.toSpecNaturalModel e B target) raw) = H
  dsimp only [raw]
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

end SHIGURE.ConstrainedChanges.NativePolynomialConditional.RawFramed
