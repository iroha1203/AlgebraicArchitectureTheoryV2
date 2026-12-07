import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramComparisonExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperSupport
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedContexts
import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonMatrixExamples

/-! # Whole native and context terminals for original polynomial diagrams

Original independent models and their original retained proof trees determine
the supported finite diagrams, all simultaneous native comparisons, and the
same indexed arithmetic and comparison-word evaluation. Shared occurrences,
fixed data, independent parameters, polynomial tests and unit inverses are
read from the original inputs.

Implementation notes: common-shape equality transports keep the same original
models and Homs. The existing full-Hom matrix/evaluation interfaces supply
literal extraction and word transport. Coefficient and context maps reuse the
original native point functions and owning coherence maps. The rich proper
input and the same mixed translation word exercise these constructions.
-/

universe u
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory PolynomialRealizations

/-- The original retained nonlinear quantity distinguishes this actual edge
from the identity even in the quotient theory category, on its genuine model. -/
theorem original_edge_not_identity :
    Theory.ofInterpretation richEquationInterpretation ≠
      (𝟙 ActualModelExamples.theory) := by
  intro same
  let B : Model ActualModelExamples.theory := targetModel.evaluate ℤ
  have functors : richEquationInterpretation.pullback = 𝟭 (Model ActualModelExamples.theory) :=
    (Theory.modelPullback_ofInterpretation richEquationInterpretation).symm.trans
      ((congrArg (fun f : ActualModelExamples.theory ⟶ ActualModelExamples.theory =>
        Theory.modelPullback f) same).trans (Theory.modelPullback_id ActualModelExamples.theory))
  have models : richEquationInterpretation.pullback.obj B = B :=
    congrArg (fun F : Model ActualModelExamples.theory ⥤ Model ActualModelExamples.theory =>
      F.obj B) functors
  -- All original sort maps are literally id, so these two native quantity
  -- function types agree; HEq is only needed while reading the arbitrary model.
  have quantities : (richEquationInterpretation.pullback.obj B).obj.quantity () =
      B.obj.quantity () :=
    eq_of_heq (congr_arg_heq (fun M : Model ActualModelExamples.theory => M.obj.quantity ()) models)
  let xs : Assignment B.obj.carrier [.state] :=
    Assignment.cons (fun _ => (2 : ℤ)) Assignment.empty
  have graph : (richEquationInterpretation.pullback.obj B).obj.Graph (.quantity ())
      xs (fun _ => (4 : ℤ)) := by
    apply (Structure.graph_quantity_iff _ _ _ _).2
    rw [quantities]
    funext j
    change (2 : ℤ) ^ 2 = 4
    norm_num
  have evaluated : (richEquationInterpretation.translation.operation (.quantity ())).Evaluates
      B.obj (xs.mapSorts richEquationInterpretation.onSort) (fun _ => (4 : ℤ)) :=
    (richEquationInterpretation.pullback_graph_iff B.obj B.property (.quantity ()) xs
      (fun _ => (4 : ℤ))).1 graph
  have unique := Term.evaluates_unique B.obj
    (richEquationInterpretation.translation.operation (.quantity ()))
    (xs.mapSorts richEquationInterpretation.onSort)
    (Term.evaluates_totalValue B.obj _ _) evaluated
  have valueAtTwo := congrFun unique (0 : Fin 1)
  change ((2 : ℤ) ^ 2) ^ 2 = 4 at valueAtTwo
  norm_num at valueAtTwo


end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture



namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory MvPolynomial DeclarationContext PolynomialRealizations

/-- The original coefficient coordinate is an actual retained state parameter. -/
def parameterCoordinate : finiteSpec.Coordinate := .inr (.inr ⟨(),(0 : Fin 1)⟩)

/-- The source-of-truth retained-coordinate predicate keeps this exact original parameter. -/
theorem parameterCoordinate_retained :
    parameterCoordinate ∈ retainedDiagramCoordinates finiteSpec properU := by
  change Declaration.sort ActualModelExamples.SortName.state ∈
    SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.properContext.declarations
  exact SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.sort_mem_properContext _

/-- The original f=Xparameter-1 uses no omitted observation coefficient. -/
theorem extraSupport (i : finiteSpec.EquationName) :
    (↑(finiteSpec.extraEquation i).vars : Set finiteSpec.Coordinate) ⊆
      retainedDiagramCoordinates finiteSpec properU := by
  classical
  intro c used
  change c ∈ ((X parameterCoordinate : MvPolynomial finiteSpec.Coordinate ℤ) - 1).vars at used
  have subset := (MvPolynomial.vars_sub_subset
    (p := (X parameterCoordinate : MvPolynomial finiteSpec.Coordinate ℤ)) (q := 1)) used
  have same : c = parameterCoordinate := by
    simpa only [MvPolynomial.vars_X, MvPolynomial.vars_one, Finset.union_empty,
      Finset.mem_singleton] using subset
  subst c
  exact parameterCoordinate_retained

/-- The original unit polynomial g=Xparameter has the same actual retained support. -/
theorem unitSupport (i : finiteSpec.UnitName) :
    (↑(finiteSpec.unitValue i).vars : Set finiteSpec.Coordinate) ⊆
      retainedDiagramCoordinates finiteSpec properU := by
  classical
  intro c used
  change c ∈ (X parameterCoordinate : MvPolynomial finiteSpec.Coordinate ℤ).vars at used
  have same : c = parameterCoordinate := by
    simpa only [MvPolynomial.vars_X, Finset.mem_singleton] using used
  subst c
  exact parameterCoordinate_retained

/-- Both vertices retain every named fixed carrier, including parameter and value. -/
theorem fixedSorts (f : finiteSpec.FixedBlock) (s : (finiteSpec.fixedSignature f).SortType) :
    Declaration.sort ((finiteSpec.fixedNames f).val.onSort s) ∈
      (properU (finiteSpec.fixedVertex f)).declarations :=
  SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.sort_mem_properContext _

/-- The original fixed nullary parameter is zero, not the omitted observation. -/
theorem fixedTotals (f : finiteSpec.FixedBlock) (t : (finiteSpec.fixedSignature f).Total) :
    Declaration.total ((finiteSpec.fixedNames f).val.onTotal t) ∈
      (properU (finiteSpec.fixedVertex f)).declarations := by
  cases t
  intro bad
  cases bad

/-- This fixed signature has no quantity; the ambient retained q remains NONEMPTY. -/
theorem fixedQuantities (f : finiteSpec.FixedBlock) (q : (finiteSpec.fixedSignature f).Quantity) :
    Declaration.quantity ((finiteSpec.fixedNames f).val.onQuantity q) ∈
      (properU (finiteSpec.fixedVertex f)).declarations := nomatch q

/-- Source and target names of every actual generator component remain in their original contexts. -/
theorem edgeSorts (e : finiteSpec.shape.Edge) (s : (finiteSpec.signature e.1).SortType) :
    Declaration.sort s ∈ (properU e.1).declarations ∧
      Declaration.sort ((finiteSpec.interpretation e).onSort s) ∈ (properU e.2.1).declarations :=
  ⟨SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.sort_mem_properContext _,
    SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.sort_mem_properContext _⟩

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture



namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory MvPolynomial DeclarationContext PolynomialRealizations
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

/-- The actual pullback source keeps the original nullary zero polynomial,
including its full coefficient array before any proper-context extraction. -/
theorem sourceModel_zero_coefficients (j : Fin 1) :
    sourceModel.val.coefficients.total ActualModelExamples.Total.zero j = 0 := by
  change (targetModel.interpretationPullback richEquationInterpretation).val.coefficients.total
    ActualModelExamples.Total.zero j = 0
  rw [NaturalModel.interpretationPullback_coefficients_total]
  change MvPolynomial.rename _
    (0 : MvPolynomial (InputCoordinate (sig := ActualModelExamples.signature) (fun _ : ActualModelExamples.SortName => 1) []) ℤ) = 0
  exact map_zero _


/-- The full independent pullback source has the originally fixed parameter
and value carriers and the same prescribed zero primitive. -/
theorem sourceModel_fixed_reduct : sourceModel.val.restrict
    NaturalInterpretationContextExamples.fixedNames.val = NaturalInterpretationContextExamples.fixedNatural 0 := by
  apply NaturalStructure.coefficients_injective
  apply CoefficientStructure.ext
  · funext f j
    cases f
    have fixedZero : (NaturalInterpretationContextExamples.fixedNatural 0).coefficients.total PUnit.unit j = 0 := by
      change algebraMap ℤ (MvPolynomial
        (InputCoordinate (sig := NaturalInterpretationContextExamples.fixedSignature)
          (fun _ : NaturalInterpretationContextExamples.fixedSignature.SortType => 1) []) ℤ) 0 = 0
      exact map_zero _
    rw [NaturalStructure.coefficients_restrict_total]
    change MvPolynomial.rename
      (totalRestrictionInputEquiv NaturalInterpretationContextExamples.fixedNames.val
        (fun _ : ActualModelExamples.SortName => 1) PUnit.unit).symm
      (sourceModel.val.coefficients.total ActualModelExamples.Total.zero j) =
        (NaturalInterpretationContextExamples.fixedNatural 0).coefficients.total PUnit.unit j
    rw [sourceModel_zero_coefficients, fixedZero]
    exact map_zero _
  · funext q
    exact isEmptyElim q

/-- The generic fixed-polynomial criterion follows from the actual full
native reduct of the original source, with its explicitly prescribed rank one. -/
theorem sourceModel_fixed_zero :
    FixedPolynomialReduct NaturalInterpretationContextExamples.fixedNames.val
      (fun _ => rfl) sourceModel.val (NaturalInterpretationContextExamples.fixedNatural 0) := by
  apply (fixedPolynomialReduct_iff_natural _ _ _ _).2
  simpa only [NaturalStructure.changeRank_rfl] using sourceModel_fixed_reduct

/-- The independent target uses the original already proved full fixed data. -/
theorem targetModel_fixed_zero :
    FixedPolynomialReduct NaturalInterpretationContextExamples.fixedNames.val
      (fun _ => rfl) targetModel.val (NaturalInterpretationContextExamples.fixedNatural 0) :=
  NaturalInterpretationContextExamples.model_fixed_zero

/-- The actual retained parameter readout is its originally supplied scalar. -/
theorem naturalData_parameter_coordinate :
    naturalData.coordinates (.inr (.inr ⟨(), (0 : Fin 1)⟩)) = 1 := rfl

/-- The original extra polynomial is exactly the retained independent
parameter minus one, with its original coefficient ring fixed. -/
private theorem proper_extra_polynomial (i : finiteSpec.EquationName) :
    finiteSpec.extraEquation i =
      (X parameterCoordinate : MvPolynomial finiteSpec.Coordinate ℤ) - 1 := rfl

/-- The original unit polynomial is that same retained parameter. -/
private theorem proper_unit_polynomial (i : finiteSpec.UnitName) :
    finiteSpec.unitValue i = (X parameterCoordinate : MvPolynomial finiteSpec.Coordinate ℤ) := rfl

/-- The actual scalar generator reads one through the original natural
coordinate array, without unfolding any original vertex model. -/
private theorem naturalData_parameter_polynomial :
    aeval naturalData.coordinates (X parameterCoordinate : MvPolynomial finiteSpec.Coordinate ℤ) = 1 :=
  (MvPolynomial.aeval_X (f := naturalData.coordinates) parameterCoordinate).trans naturalData_parameter_coordinate

/-- The actual original extra equation is discharged from its polynomial
readout and the original independent scalar input. -/
private theorem naturalData_extra_value (i : finiteSpec.EquationName) :
    aeval naturalData.coordinates (finiteSpec.extraEquation i) = 0 := by
  have polynomial := congrArg
    (fun p : MvPolynomial finiteSpec.Coordinate ℤ => aeval naturalData.coordinates p)
    (proper_extra_polynomial i)
  have scalar :
      aeval naturalData.coordinates ((X parameterCoordinate : MvPolynomial finiteSpec.Coordinate ℤ) - 1) = 0 := by
    rw [map_sub, naturalData_parameter_polynomial, map_one, sub_self]
  exact polynomial.trans scalar

/-- The original unit value is one by the exact same retained scalar readout. -/
private theorem naturalData_unit_value (i : finiteSpec.UnitName) :
    aeval naturalData.coordinates (finiteSpec.unitValue i) = 1 :=
  (congrArg (fun p : MvPolynomial finiteSpec.Coordinate ℤ => aeval naturalData.coordinates p)
    (proper_unit_polynomial i)).trans naturalData_parameter_polynomial

/-- Every original full root condition is generated from the independent
source/target models, same original edge, fixed data and actual parameter.
This fixture is formed before context selection or any arithmetic quote. -/
def diagram : SemanticDiagram finiteSpec ℤ where
  toNaturalDiagramData := naturalData
  relations r K _ _ s x j := by
    cases r
    rfl
  fixed f K _ _ := by
    cases f
    · have fixed := (fixedPolynomialReduct_iff_actual_reduct
        NaturalInterpretationContextExamples.fixedNames.val (fun _ => rfl)
          sourceModel.val (NaturalInterpretationContextExamples.fixedNatural 0)).1 sourceModel_fixed_zero K
      simpa only [Algebra.algebraMap_self, NaturalStructure.baseChange_id] using fixed
    · have fixed := (fixedPolynomialReduct_iff_actual_reduct
        NaturalInterpretationContextExamples.fixedNames.val (fun _ => rfl)
          targetModel.val (NaturalInterpretationContextExamples.fixedNatural 0)).1 targetModel_fixed_zero K
      simpa only [Algebra.algebraMap_self, NaturalStructure.baseChange_id] using fixed
  equations i := naturalData_extra_value i
  units i :=
    Eq.mpr (congrArg (fun x : ℤ => IsUnit x) (naturalData_unit_value i))
      (isUnit_one : IsUnit (1 : ℤ))

/-- The complete original unit condition chooses the inverse of the actual
parameter value one; it is not supplied as a completed source candidate. -/
theorem diagram_unitInverse : diagram.toCandidate.unitInverse () = 1 := by
  have inverse := diagram.toCandidate.unitEquation ()
  change diagram.toCandidate.unitInverse () * aeval naturalData.coordinates
    (X (.inr (.inr ⟨(), (0 : Fin 1)⟩))) = 1 at inverse
  rw [MvPolynomial.aeval_X, naturalData_parameter_coordinate, mul_one] at inverse
  exact inverse

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture



namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory MvPolynomial DeclarationContext PolynomialRealizations
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

/-- A retained quantity gives a genuine nonempty source slot in this same
proper whole fixture; its actual original polynomial is not discarded. -/
theorem quantity_slot_kept : ambientSlotKept finiteSpec properU false (.inr ⟨(), (0 : Fin 1)⟩) := by
  intro impossible
  cases impossible

/-- The original observation slot fails that same retention predicate.
The entire source still has its original eighth-degree observation polynomial. -/
theorem observation_slot_not_kept :
    ¬ ambientSlotKept finiteSpec properU false (.inl ⟨ActualModelExamples.Total.observe, (0 : Fin 1)⟩) :=
  fun kept => kept rfl

/-- The concrete original unit, composition and named trees are the ones
whose actual support has been proved; the resulting whole context input keeps
all retained primitives, fixed blocks and the original extra/unit locus. -/
def contextSpec : PolynomialDiagramSpec ℤ :=
  supportedDiagramSpec finiteSpec properU pathTrees proper_closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- The target is generated from the original independent whole diagram,
without a supplied target model, candidate or semantic equivalence. -/
def contextDiagram : SemanticDiagram contextSpec ℤ :=
  diagramContextSemantic finiteSpec properU pathTrees proper_closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport diagram

/-- The source whole tree comes from the existing arithmetic/assembly quote
of the independently constructed original whole object. -/
def sourceGeneratedCandidate := wholeDiagramQuoteCandidate finiteSpec diagram.toCandidate

/-- The target whole tree is actual heterogeneous substitution of that same
source tree, including differently sized primitive assembly inputs. -/
def substitutedCandidate : RuleCandidate (wholeDiagramRules contextSpec ℤ) none :=
  (diagramContextSubstitution finiteSpec properU pathTrees proper_closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport).candidate
      (diagramContextRuleData finiteSpec properU pathTrees proper_closed
        fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
      (diagramContextSubstitution_sound finiteSpec properU pathTrees proper_closed
        fixedSorts fixedTotals fixedQuantities extraSupport unitSupport) sourceGeneratedCandidate

/-- Actual target evaluation recovers the complete context candidate derived
from the same original object; no target quote replaces the substituted tree. -/
theorem substitutedCandidate_evaluate : substitutedCandidate.eval = contextDiagram.toCandidate := by
  have evaluated := (diagramContextSubstitution finiteSpec properU pathTrees proper_closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport).eval_candidate
      (diagramContextRuleData finiteSpec properU pathTrees proper_closed
        fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
      (diagramContextSubstitution_sound finiteSpec properU pathTrees proper_closed
        fixedSorts fixedTotals fixedQuantities extraSupport unitSupport) sourceGeneratedCandidate
  have source := wholeDiagramQuoteCandidate_eval finiteSpec diagram.toCandidate
  have readback := congrArg
    (fun c : CandidateDiagram finiteSpec ℤ => diagramContextCandidate finiteSpec properU pathTrees proper_closed
      fixedSorts fixedTotals fixedQuantities extraSupport unitSupport c.toSemantic) source
  have native := congrArg
    (diagramContextCandidate finiteSpec properU pathTrees proper_closed
      fixedSorts fixedTotals fixedQuantities extraSupport unitSupport) diagram.toCandidate_toSemantic
  exact evaluated.trans (readback.trans native)

/-- The actual whole substituted candidate recovers every retained native
vertex field, including the nonempty original q, mix and zero primitives. -/
theorem substitutedCandidate_native : substitutedCandidate.eval.toSemantic = contextDiagram := by
  have same := congrArg (fun c : CandidateDiagram contextSpec ℤ => c.toSemantic) substitutedCandidate_evaluate
  exact same.trans contextDiagram.toCandidate_toSemantic

/-- Its retained independent parameter has the original value one. -/
theorem substitutedCandidate_parameter :
    substitutedCandidate.eval.data.parameters
      ⟨(), NaturalInterpretationContextExamples.sort_mem_properContext _⟩ (0 : Fin 1) = 1 := by
  have readback := congrArg (fun c : CandidateDiagram contextSpec ℤ =>
    c.data.parameters ⟨(), NaturalInterpretationContextExamples.sort_mem_properContext _⟩ (0 : Fin 1))
      substitutedCandidate_evaluate
  exact readback

/-- Both scalar tests read the same actual retained parameter, and the
chosen inverse is the original inverse of one. -/
theorem contextDiagram_extra_unit :
    aeval contextDiagram.toNaturalDiagramData.coordinates (contextSpec.extraEquation ()) = 0 ∧
      IsUnit (aeval contextDiagram.toNaturalDiagramData.coordinates (contextSpec.unitValue ())) :=
  ⟨contextDiagram.equations (), contextDiagram.units ()⟩

/-- The same source unit inverse survives actual generated-tree evaluation. -/
theorem substitutedCandidate_unitInverse : substitutedCandidate.eval.unitInverse () = 1 := by
  have same := congrArg (fun c : CandidateDiagram contextSpec ℤ => c.unitInverse ()) substitutedCandidate_evaluate
  have inverse := (diagramContextCandidate_unitInverse finiteSpec properU pathTrees proper_closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport diagram.toCandidate ()).symm
  have roundtrip := congrArg (fun D : SemanticDiagram finiteSpec ℤ =>
    (diagramContextCandidate finiteSpec properU pathTrees proper_closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport D).unitInverse ()) diagram.toCandidate_toSemantic
  have source := diagram_unitInverse
  exact same.trans (roundtrip.symm.trans (inverse.trans source))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open PolynomialRealizations DeclarationContext

/-- The existing selected-context retention predicate keeps the original
quantity in the actual rich proper context, starting from its full names. -/
theorem selected_quantity_slot_retained :
    slotRetained (U := NaturalInterpretationContextExamples.properContext)
      (V := full NaturalInterpretationContextExamples.presentation) (fun _ => 1)
      (.inr ⟨⟨(), Set.mem_univ _⟩, (0 : Fin 1)⟩) := by
  intro impossible
  cases impossible

/-- The same selected-context predicate rejects the original observation;
this is the negative instance for source21's slotRetained itself. -/
theorem selected_observation_slot_not_retained :
    ¬ slotRetained (U := NaturalInterpretationContextExamples.properContext)
      (V := full NaturalInterpretationContextExamples.presentation) (fun _ => 1)
      (.inl ⟨⟨ActualModelExamples.Total.observe, Set.mem_univ _⟩, (0 : Fin 1)⟩) :=
  fun kept => kept rfl

/-- The omitted observation has an actual bounded coefficient coordinate
in the very same source whole diagram; zero denotes its constant monomial. -/
def omittedObservationCoordinate : finiteSpec.Coordinate :=
  .inl ⟨false, .inl ⟨ActualModelExamples.Total.observe, (0 : Fin 1), ⟨0, by simp⟩⟩⟩

/-- Coordinate retention rejects that original observation coefficient,
while parameterCoordinate_retained proves the positive instance. -/
theorem omittedObservationCoordinate_not_retained :
    omittedObservationCoordinate ∉ retainedDiagramCoordinates finiteSpec properU := by
  change ¬ Declaration.total ActualModelExamples.Total.observe ∈ (properU false).declarations
  exact fun kept => kept rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
-- Actual same-fixture native and coefficient/context consumers.
namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.CompletionCandidates

/-- The actual proper selected edge retains its original full natural
state map in every coefficient algebra and at every retained original sort. -/
theorem contextDiagram_edge_apply (K : Type) [CommRing K] [Algebra ℤ K]
    (s : Selected.SortName (properU false)) (x : Fin 1 → K) :
    (contextDiagram.edge (⟨false, true, OneEdge.step⟩ : contextSpec.shape.Edge)).val.app K s x = x := by
  change (diagramContextChange finiteSpec properU pathTrees proper_closed diagram
    ⟨false, true, OneEdge.step⟩).val.app K s x = x
  exact (diagramContextChange_apply finiteSpec properU pathTrees proper_closed diagram
    ⟨false, true, OneEdge.step⟩ K s x).trans rfl

/-- The generated heterogeneous target tree reads back the same entire
proper native edge map, including its retained nonlinear interpretation. -/
theorem substitutedCandidate_edge_apply (K : Type) [CommRing K] [Algebra ℤ K]
    (s : Selected.SortName (properU false)) (x : Fin 1 → K) :
    (substitutedCandidate.eval.toSemantic.edge
      (⟨false, true, OneEdge.step⟩ : contextSpec.shape.Edge)).val.app K s x = x := by
  have same := congrArg (fun E : SemanticDiagram contextSpec ℤ =>
    (E.edge (⟨false, true, OneEdge.step⟩ : contextSpec.shape.Edge)).val.app K s x)
      substitutedCandidate_native
  exact same.trans (contextDiagram_edge_apply K s x)

/-- The original nonflat integer reduction is supplied as its actual
integer-algebra homomorphism to the existing whole coefficient transport. -/
def properReduction : ℤ →ₐ[ℤ] ZMod 2 :=
  NaturalInterpretationDegreeExamples.reductionRingHom.toIntAlgHom

/-- The same independently supplied proper whole object satisfies the full
coefficient/context square at the native semantic diagram, not only its scalar array.
For every source comparison word the same inputs `finiteSpec`, `properU`,
`pathTrees`, `proper_closed` and the proved retained supports instantiate the
owning `diagramContextSyntaxCoefficientIso`; its original compositor is reused. -/
theorem proper_coefficient_context_square :
    diagramContextSemantic finiteSpec properU pathTrees proper_closed
      fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
      ((semanticDiagramCoefficientFunctor properReduction).obj diagram) =
    (semanticDiagramCoefficientFunctor properReduction).obj contextDiagram :=
  diagramContextSemantic_baseChange finiteSpec properU pathTrees proper_closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport diagram properReduction

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.PolynomialIndexedProperContextExample

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.SetTheory
  SemanticChanges.CompletionCandidates RichProperWholeFixture

/-- The same rich proper context, nonempty original Law and retained
nonlinear generators discharge the raw indexed original support input.
Every authored path tree is reused from the accepted original fixture. -/
def properOriginalContextInput :
    IndexedContextInput (fun _ : Discrete PUnit.{1} => finiteSpec) finiteSpec.shape (fun _ => rfl)
      (constantOriginalDiagramIndex finiteSpec (Discrete PUnit.{1})) (fun _ => properU) :=
  constantIndexedContextInput finiteSpec (Discrete PUnit.{1}) pathTrees properU proper_closed

/-- The raw product representative at the actual original generator is that
same stored nonlinear interpretation, including every original proof node. -/
theorem properOriginalContextInput_edge_tree (i : Discrete PUnit.{1}) (e : finiteSpec.shape.Edge) :
    HEq (properOriginalContextInput.representatives.representative
      (⟨𝟙 i,e.2.2.toPath⟩ : (⟨i,e.1⟩ : Discrete PUnit.{1} × Paths finiteSpec.shape.Vertex) ⟶
        ⟨i,e.2.1⟩)) (finiteSpec.interpretation e) :=
  properOriginalContextInput.edge_tree i e

/-- The same rich input still rejects the omitted original observation
slot; the indexed context input does not replace the proper context by full. -/
theorem properOriginalContextInput_observation_not_kept :
    ¬ ambientSlotKept finiteSpec properU false
      (.inl ⟨ActualModelExamples.Total.observe, (0 : Fin 1)⟩) :=
  observation_slot_not_kept

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.PolynomialIndexedProperContextExample

namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- Extract the literal original coefficient record from every independent
indexed native diagram and every full original comparison. The map is
derived from the established native/GL Hom bijection at the same index. -/
def indexedSemanticExtraction :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    IndexedSemanticDiagram P (R := R) ⥤ IndexedDiagramCandidate P R := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  let E := indexedCandidateEvaluation (R := R) P Q same T
  let hE := indexedCandidateEvaluationFullyFaithful (R := R) P Q same T
  letI : E.Faithful := hE.faithful
  refine Functor.Faithful.div (𝟭 (IndexedSemanticDiagram P (R := R))) E
    (indexedSemanticCandidate (R := R) P)
    (indexedSemanticCandidate_object (R := R) P)
    (fun {D F} a => hE.preimage
      (eqToHom (indexedSemanticCandidate_object (R := R) P D) ≫ a ≫
        eqToHom (indexedSemanticCandidate_object (R := R) P F).symm)) ?_
  intro D F a
  rw [Functor.FullyFaithful.map_preimage]
  exact (conj_eqToHom_iff_heq _ _
    (indexedSemanticCandidate_object (R := R) P D)
    (indexedSemanticCandidate_object (R := R) P F)).1 rfl

/-- Literal all-object extraction followed by the same arbitrary-Hom
evaluation recovers each independent native object and native comparison. -/
def indexedSemanticExtractionIso :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    indexedSemanticExtraction (R := R) P Q same T ⋙
      indexedCandidateEvaluation (R := R) P Q same T ≅
        𝟭 (IndexedSemanticDiagram P (R := R)) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  refine NatIso.ofComponents
    (fun D => eqToIso (indexedSemanticCandidate_object (R := R) P D)) ?_
  intro D E a
  change (indexedCandidateEvaluation (R := R) P Q same T).map
      ((indexedCandidateEvaluationFullyFaithful (R := R) P Q same T).preimage
        (eqToHom (indexedSemanticCandidate_object (R := R) P D) ≫ a ≫
          eqToHom (indexedSemanticCandidate_object (R := R) P E).symm)) ≫
        eqToHom (indexedSemanticCandidate_object (R := R) P E) =
      eqToHom (indexedSemanticCandidate_object (R := R) P D) ≫ a
  rw [Functor.FullyFaithful.map_preimage]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

/-- The same actual context action on full GL candidates is obtained by
original evaluation, the derived arbitrary-native-Hom context functor and
literal original coefficient extraction. -/
def indexedCandidateContextFunctor (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    IndexedDiagramCandidate P R ⥤ IndexedDiagramCandidate Cctx R := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  exact (indexedCandidateEvaluation (R := R) P Q same T ⋙
    indexedSemanticContextFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A) ⋙
      indexedSemanticExtraction (R := R) Cctx Q same (TCctx A)

/-- The candidate context functor has the same literal original root value
as the actual heterogeneous arithmetic substitution, at the same index. -/
theorem indexedCandidateContextFunctor_object (A : IndexedContextInput P Q same T U)
    (c : IndexedDiagramCandidate P R) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    (indexedCandidateContextFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).obj c =
      (⟨c.1, diagramContextCandidate (P c.1) (U c.1) (trees c.1) (closed c.1)
        (fixedSorts c.1) (fixedTotals c.1) (fixedQuantities c.1)
        (extraSupport c.1) (unitSupport c.1) c.2.toSemantic⟩ : IndexedDiagramCandidate Cctx R) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  rfl

/-- Candidate evaluation commutes with context restriction on all original
cross-index full GL Homs, not just their individual vertex projections. -/
def indexedCandidateContextEvaluationIso (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    indexedCandidateContextFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ⋙
      indexedCandidateEvaluation (R := R) Cctx Q same (TCctx A) ≅
        indexedCandidateEvaluation (R := R) P Q same T ⋙
          indexedSemanticContextFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  let W := indexedCandidateEvaluation (R := R) P Q same T ⋙
    indexedSemanticContextFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let X := indexedSemanticExtraction (R := R) Cctx Q same (TCctx A)
  let E := indexedCandidateEvaluation (R := R) Cctx Q same (TCctx A)
  exact Functor.associator W X E ≪≫
    CategoryTheory.Functor.isoWhiskerLeft W
      (indexedSemanticExtractionIso (R := R) Cctx Q same (TCctx A)) ≪≫
        Functor.rightUnitor W

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

local notation "subCtx" => indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "dataCtx" => indexedDiagramContextRuleData (R := R) P U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "soundCtx" => indexedDiagramContextSubstitution_sound (R := R) P U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "candidateCtx" => indexedCandidateContextFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- Substitute the actual heterogeneous original arithmetic tree, retaining
its original index tag and each retained assembly node. -/
def indexedContextSyntaxObject (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    SyntaxGroupoid (indexedDiagramPresentation P R) →
      SyntaxGroupoid (indexedDiagramPresentation Cctx R) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  intro x
  exact (CategoryTheory.Quotient.functor (RecordComparisonRelation (indexedDiagramRules Cctx R))).obj
    ((Quiver.FreeGroupoid.of
      (RuleVertex (RuleComparisonGraph.recordArrows (indexedDiagramRules Cctx R)))).obj
        ⟨(subCtx).candidate dataCtx soundCtx x.as.as.candidate⟩)

/-- Recursive evaluation of the same substituted tree gives the same
native-derived full candidate context value. -/
theorem indexedContextSyntaxObject_evaluation (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    ∀ (x : SyntaxGroupoid (indexedDiagramPresentation P R)),
      (indexedDiagramNormalFormFunctor Cctx R).obj (indexedContextSyntaxObject (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A x) =
        (indexedDiagramNormalFormFunctor P R ⋙ candidateCtx A).obj x := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  intro x
  change ((subCtx).candidate dataCtx soundCtx x.as.as.candidate).eval = _
  rw [indexedDiagramContextSubstitution_candidate]
  exact (indexedCandidateContextFunctor_object (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
    x.as.as.candidate.eval).symm

/-- All original comparison words are transported at their actual substituted
tree endpoints, through the established full-Hom normal form. -/
def indexedContextSyntaxArrow (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    ∀ {x y : SyntaxGroupoid (indexedDiagramPresentation P R)}, (x ⟶ y) →
      (indexedContextSyntaxObject (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A x ⟶ indexedContextSyntaxObject (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A y) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  intro x y f
  exact (indexedDiagramNormalFormFullyFaithful Cctx R).preimage
    (eqToHom (indexedContextSyntaxObject_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A x) ≫
      (indexedDiagramNormalFormFunctor P R ⋙ candidateCtx A).map f ≫
        eqToHom (indexedContextSyntaxObject_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A y).symm)

/-- Every whole substituted word evaluates to its same full context comparison,
including products, inverse words and arbitrary original index arrows. -/
theorem indexedContextSyntaxArrow_evaluation (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    ∀ {x y : SyntaxGroupoid (indexedDiagramPresentation P R)} (f : x ⟶ y),
      (indexedDiagramNormalFormFunctor Cctx R).map (indexedContextSyntaxArrow (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A f) ≍
        (indexedDiagramNormalFormFunctor P R ⋙ candidateCtx A).map f := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  intro x y f
  rw [indexedContextSyntaxArrow, (indexedDiagramNormalFormFullyFaithful Cctx R).map_preimage]
  exact (conj_eqToHom_iff_heq _ _ (indexedContextSyntaxObject_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A x) (indexedContextSyntaxObject_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A y)).1 rfl

/-- The actual original tree substitution and full comparison-word action
form one syntax functor. Functor laws reuse the existing faithful division. -/
def indexedContextSyntaxFunctor (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    SyntaxGroupoid (indexedDiagramPresentation P R) ⥤
      SyntaxGroupoid (indexedDiagramPresentation Cctx R) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  exact Functor.Faithful.div (indexedDiagramNormalFormFunctor P R ⋙ candidateCtx A)
    (indexedDiagramNormalFormFunctor Cctx R) (indexedContextSyntaxObject (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A) (indexedContextSyntaxObject_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A) (indexedContextSyntaxArrow (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A)
    (fun {_ _} {f} => indexedContextSyntaxArrow_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A f)

/-- Evaluation commutes with the actual original heterogeneous substitution
on every original arithmetic object and every full comparison word. -/
theorem indexedContextSyntaxFunctor_evaluation (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ⋙ indexedDiagramNormalFormFunctor Cctx R =
      indexedDiagramNormalFormFunctor P R ⋙ candidateCtx A := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  apply Functor.hext
  · exact indexedContextSyntaxObject_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  · intro x y f
    exact indexedContextSyntaxArrow_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A f

/-- The same Hpoly indexed syntax evaluation is natural for supported context
restriction on all original independent native objects and all cross-index
comparisons. No target equivalence or state action is an input. -/
def indexedContextNativeEvaluationIso (A : IndexedContextInput P Q same T U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ⋙ indexedDiagramEvaluation (R := R) Cctx Q same (TCctx A) ≅
      indexedDiagramEvaluation (R := R) P Q same T ⋙
        indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  let F := indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let S := indexedDiagramNormalFormFunctor P R
  let QF := indexedDiagramNormalFormFunctor Cctx R
  let E0 := indexedCandidateEvaluation (R := R) P Q same T
  let E1 := indexedCandidateEvaluation (R := R) Cctx Q same (TCctx A)
  let C := indexedCandidateContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let N := indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  exact (Functor.associator F QF E1).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (eqToIso (indexedContextSyntaxFunctor_evaluation (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A)) E1 ≪≫
    Functor.associator S C E1 ≪≫
    CategoryTheory.Functor.isoWhiskerLeft S
      (indexedCandidateContextEvaluationIso (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A) ≪≫
        (Functor.associator S E0 N).symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedNativeComparisons PolynomialIndexedCoefficients

variable {k : Type u} [CommRing k]
variable (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Cspec" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport


/-- Retained names and their full prescribed vectors, independent of the
coefficient ring and of the values in any original model. -/
def contextRankPointsForget (Q : FiniteDiagramPresentation.{u}) (same : P.shape = Q)
    (K : Type u) (v : Q.Vertex) :
    (Σ s, Fin (rankAtShape Cspec Q same v s) → K) →
      (Σ s, Fin (rankAtShape P Q same v s) → K)
  | ⟨s,x⟩ => ⟨contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport Q same v s,
    cast (congrArg (fun n => Fin n → K)
      (congrFun (contextRankAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport Q same v) s)) x⟩

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The actual context forgetting map has exactly that same full-vector
readout in the existing prescribed-rank charts. -/
theorem diagramContextPointsForget_chart
    (Q : FiniteDiagramPresentation.{u}) (same : P.shape = Q)
    (D : SemanticDiagram P R) (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex)
    (p : Σ s, Fin (rankAtShape Cspec Q same v s) → K) :
    diagramContextPointsForgetAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport Q same D K v
      (originalPointEquiv Cspec Q same K
        (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport D) v p) =
      originalPointEquiv P Q same K D v
        (contextRankPointsForget P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport Q same K v p) := by
  cases same
  rcases p with ⟨s,x⟩
  dsimp only [diagramContextPointsForgetAtShape, Function.comp_apply]
  simp only [eqToHom_refl, PolynomialIndexedPoints.map_id, id_eq]
  rfl

/-- The chart retains all original context points. Its injectivity is the
already established actual retained-name forgetting injectivity. -/
theorem contextRankPointsForget_injective
    (Q : FiniteDiagramPresentation.{u}) (same : P.shape = Q)
    (D : SemanticDiagram P R) (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex) :
    Function.Injective (contextRankPointsForget P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport Q same K v) := by
  intro p q h
  apply (originalPointEquiv Cspec Q same K
    (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport D) v).injective
  have injective : Function.Injective
      (diagramContextPointsForgetAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport Q same D K v) :=
    (PolynomialIndexedPoints.eqToHom_injective K
      (originalTotalAtShape_eq P Q same D v).symm).comp
      ((contextPointsForget_injective D
        (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) v)) K).comp
          (PolynomialIndexedPoints.eqToHom_injective K
            (contextTotalAtShape_eq P U trees closed fixedSorts fixedTotals fixedQuantities
              extraSupport unitSupport Q same D v)))
  apply injective
  change diagramContextPointsForgetAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport Q same D K v _ =
    diagramContextPointsForgetAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport Q same D K v _
  rw [diagramContextPointsForget_chart, diagramContextPointsForget_chart, h]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedNativeComparisons PolynomialIndexedCoefficients

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- The same native point map in the existing original prescribed-rank
charts. This only reads the original full vertex Iso. -/
def indexedComparisonPointReadout
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E)
    (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K] :
    (Σ s, Fin (rankAtShape (P D.1) Q (same D.1) v s) → K) →
      (Σ s, Fin (rankAtShape (P E.1) Q (same E.1) v s) → K) :=
  (originalPointEquiv (P E.1) Q (same E.1) K E.2 v).symm ∘
    PolynomialIndexedPoints.map K (a.vertexIso v).hom ∘
      originalPointEquiv (P D.1) Q (same D.1) K D.2 v

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctx" => indexedContextObject P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "cmap" => indexedContextComparison P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "forget" => fun i K v => contextRankPointsForget (P i) (U i) (trees i) (closed i)
  (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) K v

/-- Actual context restriction commutes with the same full original point
readout, before or after any coefficient ring is chosen. -/
theorem indexedContextComparison_chart (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E)
    (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K]
    (p : Σ s, Fin (rankAtShape (Cctx D.1) Q (same D.1) v s) → K) :
    forget E.1 K v (indexedComparisonPointReadout Cctx Q same (TCctx A) (cmap A a) v K p) =
      indexedComparisonPointReadout P Q same T a v K (forget D.1 K v p) := by
  apply (originalPointEquiv (P E.1) Q (same E.1) K E.2 v).injective
  have source := diagramContextPointsForget_chart (P D.1) (U D.1) (trees D.1) (closed D.1)
    (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1)
    (unitSupport D.1) Q (same D.1) D.2 K v p
  have target := diagramContextPointsForget_chart (P E.1) (U E.1) (trees E.1) (closed E.1)
    (fixedSorts E.1) (fixedTotals E.1) (fixedQuantities E.1) (extraSupport E.1)
    (unitSupport E.1) Q (same E.1) E.2 K v
      (indexedComparisonPointReadout Cctx Q same (TCctx A) (cmap A a) v K p)
  have whole := indexedContextVertexIso_points P Q same T U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport A a v K
      (originalPointEquiv (Cctx D.1) Q (same D.1) K (ctx D).2 v p)
  dsimp only [indexedComparisonPointReadout, Function.comp_apply] at target ⊢
  rw [← target]
  dsimp only [indexedContextObject, indexedDiagramContextSpecs]
  simp only [Equiv.apply_symm_apply]
  exact whole.trans (congrArg (PolynomialIndexedPoints.map K (a.vertexIso v).hom) source)

omit [Groupoid I] in
/-- The original whole context/coefficient model equality, at the same
original index. The coefficient implementation barriers only expose their
already proved literal original semantic coefficient objects here. -/
theorem indexedContextCoefficient_fiber (b : R →ₐ[k] S)
    (D : IndexedSemanticDiagram P (R := R)) :
    (ctx (PolynomialIndexedCoefficients.object P b D)).2 =
      (PolynomialIndexedCoefficients.object Cctx b (ctx D)).2 := by
  change diagramContextSemantic (P D.1) (U D.1) (trees D.1) (closed D.1)
      (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1)
      (unitSupport D.1) (PolynomialIndexedCoefficients.fiberObject P b D) =
    PolynomialIndexedCoefficients.fiberObject Cctx b (ctx D)
  rw [PolynomialIndexedCoefficients.fiberObject_eq, PolynomialIndexedCoefficients.fiberObject_eq]
  exact diagramContextSemantic_baseChange (P D.1) (U D.1) (trees D.1) (closed D.1)
    (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1)
    (unitSupport D.1) D.2 b

omit [Groupoid I] in
/-- Both original composite functors agree on every independent native
object, retaining its original index. -/
theorem indexedContextCoefficient_object (b : R →ₐ[k] S)
    (D : IndexedSemanticDiagram P (R := R)) :
    ctx (PolynomialIndexedCoefficients.object P b D) =
      PolynomialIndexedCoefficients.object Cctx b (ctx D) :=
  congrArg (fun F : SemanticDiagram (Cctx D.1) S =>
    (⟨D.1,F⟩ : IndexedSemanticDiagram Cctx (R := S)))
      (indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b D)

/-- All original native state maps in both orders of coefficient/context
change coincide in the same full prescribed-rank chart, on every algebra.
The arbitrary original index and χ/κ remain those of the original functors. -/
theorem indexedContextCoefficient_chart (A : IndexedContextInput P Q same T U)
    (b : R →ₐ[k] S) {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E)
    (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra S K] :
    indexedComparisonPointReadout Cctx Q same (TCctx A)
        (cmap A (PolynomialIndexedCoefficients.comparison P Q same T b a)) v K =
      indexedComparisonPointReadout Cctx Q same (TCctx A)
        (PolynomialIndexedCoefficients.comparison Cctx Q same (TCctx A) b (cmap A a)) v K := by
  letI : Algebra R K := Algebra.compHom K b.toRingHom
  funext p
  apply contextRankPointsForget_injective (P E.1) (U E.1) (trees E.1) (closed E.1)
    (fixedSorts E.1) (fixedTotals E.1) (fixedQuantities E.1) (extraSupport E.1)
    (unitSupport E.1) Q (same E.1) (PolynomialIndexedCoefficients.object P b E).2 K v
  have original := comparison_chart_points P Q same T b a v K
  have selected := comparison_chart_points Cctx Q same (TCctx A) b (cmap A a) v K
  calc
    _ = indexedComparisonPointReadout P Q same T
        (PolynomialIndexedCoefficients.comparison P Q same T b a) v K (forget D.1 K v p) :=
      indexedContextComparison_chart P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A _ v K p
    _ = indexedComparisonPointReadout P Q same T a v K (forget D.1 K v p) :=
      congrFun original _
    _ = forget E.1 K v (indexedComparisonPointReadout Cctx Q same (TCctx A) (cmap A a) v K p) :=
      (indexedContextComparison_chart P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A a v K p).symm
    _ = _ := congrArg (forget E.1 K v) (congrFun selected p).symm

/-- Original full readouts compose through the existing native groupoid. -/
theorem indexedComparisonPointReadout_comp
    {D E F : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E)
    (c : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) E F)
    (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K] :
    indexedComparisonPointReadout P Q same T (Comparison.trans a c) v K =
      indexedComparisonPointReadout P Q same T c v K ∘
        indexedComparisonPointReadout P Q same T a v K := by
  funext p
  dsimp only [indexedComparisonPointReadout, Comparison.trans, Iso.trans_hom, Function.comp_apply]
  rw [PolynomialIndexedPoints.map_comp]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- A same-index original model equality has its identity original index. -/
theorem indexedComparisonFiberEq_index {i : I}
    {D E : SemanticDiagram (P i) R} (h : D = E) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    (eqToHom (congrArg (fun F : SemanticDiagram (P i) R =>
      (⟨i,F⟩ : IndexedSemanticDiagram P (R := R))) h)).index = 𝟙 i := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  cases h
  rfl

/-- An equality between the same original models changes no full-vector
coordinate in the original prescribed-rank chart. -/
theorem indexedComparisonFiberEq_chart {i : I}
    {D E : SemanticDiagram (P i) R} (h : D = E)
    (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K] :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    indexedComparisonPointReadout P Q same T
      (eqToHom (congrArg (fun F : SemanticDiagram (P i) R =>
        (⟨i,F⟩ : IndexedSemanticDiagram P (R := R))) h)) v K = id := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  cases h
  funext p
  change (originalPointEquiv (P i) Q (same i) K D v).symm
    (PolynomialIndexedPoints.map K (𝟙 _)
      (originalPointEquiv (P i) Q (same i) K D v p)) = p
  rw [PolynomialIndexedPoints.map_id]
  exact (originalPointEquiv (P i) Q (same i) K D v).symm_apply_apply p

/-- The actual original index and full point readouts determine the entire
native comparison, including every edge and the four original pin families. -/
theorem indexedComparisonPointReadout_ext
    {D E : IndexedSemanticDiagram P (R := R)}
    {a c : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E}
    (index : a.index = c.index)
    (points : ∀ (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K],
      indexedComparisonPointReadout P Q same T a v K =
        indexedComparisonPointReadout P Q same T c v K) : a = c := by
  apply Comparison.ext index
  funext v
  apply Iso.ext
  apply PolynomialIndexedPoints.hom_ext
  · exact (a.vertex_base v).trans
      ((congrArg (fun φ => (T.theory.toTheoryIndex.theory v).map φ) index).trans
        (c.vertex_base v).symm)
  · intro K inst alg
    funext p
    apply (originalPointEquiv (P E.1) Q (same E.1) K E.2 v).symm.injective
    have read := congrFun (points v K)
      ((originalPointEquiv (P D.1) Q (same D.1) K D.2 v).symm p)
    simpa only [indexedComparisonPointReadout, Function.comp_apply, Equiv.apply_symm_apply] using read

/-- Arbitrary coefficient change and supported context restriction commute
on the same original whole native groupoids. Components are precisely the
original all-object context/base-change equality; naturality is proved on
every full original Hom and every target coefficient algebra. -/
def indexedSemanticContextCoefficientIso (A : IndexedContextInput P Q same T U)
    (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
    indexedSemanticCoefficientFunctor P Q same T b ⋙
        indexedSemanticContextFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals
          fixedQuantities extraSupport unitSupport A ≅
      indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A ⋙
          indexedSemanticCoefficientFunctor Cctx Q same (TCctx A) b := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
  refine NatIso.ofComponents (fun D => eqToIso
    (indexedContextCoefficient_object P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport b D)) ?_
  intro D E a
  apply indexedComparisonPointReadout_ext Cctx Q same (TCctx A)
  · change (cmap A (PolynomialIndexedCoefficients.comparison P Q same T b a)).index ≫
        (eqToHom (indexedContextCoefficient_object P U trees closed fixedSorts fixedTotals
          fixedQuantities extraSupport unitSupport b E)).index =
      (eqToHom (indexedContextCoefficient_object P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b D)).index ≫
          (PolynomialIndexedCoefficients.comparison Cctx Q same (TCctx A) b (cmap A a)).index
    have sourceIndex := indexedComparisonFiberEq_index Cctx Q same (TCctx A)
      (indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b D)
    have targetIndex := indexedComparisonFiberEq_index Cctx Q same (TCctx A)
      (indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b E)
    rw [sourceIndex, targetIndex]
    change a.index ≫ 𝟙 E.1 = 𝟙 D.1 ≫ a.index
    rw [Category.comp_id, Category.id_comp]
  · intro v K inst alg
    change indexedComparisonPointReadout Cctx Q same (TCctx A)
        (Comparison.trans (cmap A (PolynomialIndexedCoefficients.comparison P Q same T b a))
          (eqToHom (indexedContextCoefficient_object P U trees closed fixedSorts fixedTotals
            fixedQuantities extraSupport unitSupport b E))) v K =
      indexedComparisonPointReadout Cctx Q same (TCctx A)
        (Comparison.trans
          (eqToHom (indexedContextCoefficient_object P U trees closed fixedSorts fixedTotals
            fixedQuantities extraSupport unitSupport b D))
          (PolynomialIndexedCoefficients.comparison Cctx Q same (TCctx A) b (cmap A a))) v K
    have sourcePoints := indexedComparisonFiberEq_chart Cctx Q same (TCctx A)
      (indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b D) v K
    have targetPoints := indexedComparisonFiberEq_chart Cctx Q same (TCctx A)
      (indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b E) v K
    rw [indexedComparisonPointReadout_comp, indexedComparisonPointReadout_comp,
      sourcePoints, targetPoints]
    simp only [Function.id_comp, Function.comp_id]
    exact indexedContextCoefficient_chart P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A b a v K

namespace EvaluationSquare

variable {C₀ C₁ C₂ C₃ D₀ D₁ D₂ D₃ : Type*}
  [Category C₀] [Category C₁] [Category C₂] [Category C₃]
  [Category D₀] [Category D₁] [Category D₂] [Category D₃]

/-- Transport a proved whole square through the same four evaluation
comparisons. This does not choose objects, Homs or state actions. -/
def imageIso
    (E₀ : C₀ ⥤ D₀) (E₁ : C₁ ⥤ D₁) (E₂ : C₂ ⥤ D₂) (E₃ : C₃ ⥤ D₃)
    (F : C₀ ⥤ C₁) (G : C₀ ⥤ C₂) (H : C₁ ⥤ C₃) (J : C₂ ⥤ C₃)
    (f : D₀ ⥤ D₁) (g : D₀ ⥤ D₂) (h : D₁ ⥤ D₃) (j : D₂ ⥤ D₃)
    (eF : E₀ ⋙ f ≅ F ⋙ E₁) (eG : E₀ ⋙ g ≅ G ⋙ E₂)
    (eH : E₁ ⋙ h ≅ H ⋙ E₃) (eJ : E₂ ⋙ j ≅ J ⋙ E₃)
    (square : f ⋙ h ≅ g ⋙ j) : (F ⋙ H) ⋙ E₃ ≅ (G ⋙ J) ⋙ E₃ :=
  Functor.associator F H E₃ ≪≫
    Functor.isoWhiskerLeft F eH.symm ≪≫
    (Functor.associator F E₁ h).symm ≪≫
    Functor.isoWhiskerRight eF.symm h ≪≫
    Functor.associator E₀ f h ≪≫
    Functor.isoWhiskerLeft E₀ square ≪≫
    (Functor.associator E₀ g j).symm ≪≫
    Functor.isoWhiskerRight eG j ≪≫
    Functor.associator G E₂ j ≪≫
    Functor.isoWhiskerLeft G eJ ≪≫
    (Functor.associator G J E₃).symm

/-- Reflect a whole natural Iso through the established all-Hom evaluation
bijection; components and naturality use its same preimage, without new data. -/
def reflectIso (E : C₃ ⥤ D₃) (fully : E.FullyFaithful)
    {L M : C₀ ⥤ C₃} (e : L ⋙ E ≅ M ⋙ E) : L ≅ M := by
  refine NatIso.ofComponents (fun X => fully.preimageIso (e.app X)) ?_
  intro X Y a
  apply fully.map_injective
  simpa only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage] using e.hom.naturality a

end EvaluationSquare

/-- The same proved native coefficient/context square on every original
full GL candidate and every original comparison, transported through the existing
all-object/all-Hom evaluation and its same fully faithful preimage. -/
def indexedCandidateContextCoefficientIso (A : IndexedContextInput P Q same T U)
    (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := S) Cctx Q same (TCctx A)
    indexedCandidateCoefficientFunctor P Q same T b ⋙
        indexedCandidateContextFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ≅
      indexedCandidateContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ⋙
        indexedCandidateCoefficientFunctor Cctx Q same (TCctx A) b := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := S) Cctx Q same (TCctx A)
  let E₀ := indexedCandidateEvaluation (R := R) P Q same T
  let E₁ := indexedCandidateEvaluation (R := S) P Q same T
  let E₂ := indexedCandidateEvaluation (R := R) Cctx Q same (TCctx A)
  let E₃ := indexedCandidateEvaluation (R := S) Cctx Q same (TCctx A)
  let F := indexedCandidateCoefficientFunctor P Q same T b
  let G := indexedCandidateContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let H := indexedCandidateContextFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let J := indexedCandidateCoefficientFunctor Cctx Q same (TCctx A) b
  let f := indexedSemanticCoefficientFunctor P Q same T b
  let g := indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let h := indexedSemanticContextFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let j := indexedSemanticCoefficientFunctor Cctx Q same (TCctx A) b
  exact EvaluationSquare.reflectIso E₃
    (indexedCandidateEvaluationFullyFaithful (R := S) Cctx Q same (TCctx A))
    (EvaluationSquare.imageIso E₀ E₁ E₂ E₃ F G H J f g h j
      (indexedCandidateCoefficientEvaluationIso P Q same T b)
      (indexedCandidateContextEvaluationIso (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).symm
      (indexedCandidateContextEvaluationIso (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).symm
      (indexedCandidateCoefficientEvaluationIso Cctx Q same (TCctx A) b)
      (indexedSemanticContextCoefficientIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A b))

/-- The same proved native coefficient/context square on every original
heterogeneous arithmetic word, transported through the existing
all-object/all-Hom evaluation and its same fully faithful preimage. -/
def indexedSyntaxContextCoefficientIso (A : IndexedContextInput P Q same T U)
    (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := S) Cctx Q same (TCctx A)
    indexedDiagramSyntaxCoefficientFunctor P Q same T b ⋙
        indexedContextSyntaxFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ≅
      indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A ⋙
        indexedDiagramSyntaxCoefficientFunctor Cctx Q same (TCctx A) b := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := S) Cctx Q same (TCctx A)
  let E₀ := indexedDiagramEvaluation (R := R) P Q same T
  let E₁ := indexedDiagramEvaluation (R := S) P Q same T
  let E₂ := indexedDiagramEvaluation (R := R) Cctx Q same (TCctx A)
  let E₃ := indexedDiagramEvaluation (R := S) Cctx Q same (TCctx A)
  let F := indexedDiagramSyntaxCoefficientFunctor P Q same T b
  let G := indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let H := indexedContextSyntaxFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let J := indexedDiagramSyntaxCoefficientFunctor Cctx Q same (TCctx A) b
  let f := indexedSemanticCoefficientFunctor P Q same T b
  let g := indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let h := indexedSemanticContextFunctor (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  let j := indexedSemanticCoefficientFunctor Cctx Q same (TCctx A) b
  exact EvaluationSquare.reflectIso E₃
    (indexedDiagramEvaluationFullyFaithful (R := S) Cctx Q same (TCctx A))
    (EvaluationSquare.imageIso E₀ E₁ E₂ E₃ F G H J f g h j
      (indexedDiagramNativeCoefficientEvaluationIso P Q same T b)
      (indexedContextNativeEvaluationIso (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).symm
      (indexedContextNativeEvaluationIso (R := S) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).symm
      (indexedDiagramNativeCoefficientEvaluationIso Cctx Q same (TCctx A) b)
      (indexedSemanticContextCoefficientIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A b))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory

/-- Ordinary naturality conjugation at original object identifications.
The context application below uses its already constructed whole native
functor and its already proved actual-tree evaluation naturality. -/
private theorem contextQuotedConjugation
    {S T N M : Type*} [Category S] [Category T] [Category N] [Category M]
    (F : S ⥤ T) (ES : S ⥤ N) (ET : T ⥤ M) (C : N ⥤ M)
    (η : F ⋙ ET ≅ ES ⋙ C) {x y : S} {D E : N}
    (source : ES.obj x ≅ D) (target : ES.obj y ≅ E) (w : x ⟶ y) :
    Iso.homCongr (η.app x ≪≫ C.mapIso source) (η.app y ≪≫ C.mapIso target)
        (ET.map (F.map w)) =
      C.map (Iso.homCongr source target (ES.map w)) := by
  have natural : Iso.homCongr (η.app x) (η.app y) (ET.map (F.map w)) =
      C.map (ES.map w) := by
    change η.inv.app x ≫ (F ⋙ ET).map w ≫ η.hom.app y = (ES ⋙ C).map w
    rw [η.hom.naturality w, ← Category.assoc, η.inv_hom_id_app, Category.id_comp]
  calc
    _ = Iso.homCongr (C.mapIso source) (C.mapIso target)
        (Iso.homCongr (η.app x) (η.app y) (ET.map (F.map w))) :=
      Iso.homCongr_trans _ _ _ _ _
    _ = Iso.homCongr (C.mapIso source) (C.mapIso target) (C.map (ES.map w)) :=
      congrArg (Iso.homCongr (C.mapIso source) (C.mapIso target)) natural
    _ = _ := (C.map_homCongr source target (ES.map w)).symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

/-- Identify evaluation of the actual substituted original quote with the
actual context object using the same proved evaluation naturality. -/
def indexedContextQuoteBridge (A : IndexedContextInput P Q same T U)
    (D : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    (indexedDiagramEvaluation (R := R) Cctx Q same (TCctx A)).obj
        ((indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).obj (indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D))) ≅
      (indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).obj D := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  exact (indexedContextNativeEvaluationIso (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).app (indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D)) ≪≫
    (indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).mapIso
      (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T D))

/-- Read a whole native comparison from the actual context-substituted word
at the same original quote endpoints. Every source/target inverse is retained. -/
def indexedContextQuotedNativeHom (A : IndexedContextInput P Q same T U)
    (D E : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    (indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D) ⟶ indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P E)) →
      ((indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).obj D ⟶ (indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).obj E) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  intro w
  exact Iso.homCongr (indexedContextQuoteBridge (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A D) (indexedContextQuoteBridge (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E)
    ((indexedDiagramEvaluation (R := R) Cctx Q same (TCctx A)).map
      ((indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).map w))

/-- The actual substituted word recovers precisely the full native context
image of the same original all-Hom evaluation, for every original word. -/
theorem indexedContextQuotedNativeHom_evaluation (A : IndexedContextInput P Q same T U)
    (D E : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
    ∀ (w : indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D) ⟶ indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P E)),
      indexedContextQuotedNativeHom (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A D E w =
        (indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).map (indexedDiagramQuotedHomEquiv (R := R) P Q same T D E w) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) Cctx Q same (TCctx A)
  intro w
  exact contextQuotedConjugation
    (indexedContextSyntaxFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A) (indexedDiagramEvaluation (R := R) P Q same T)
    (indexedDiagramEvaluation (R := R) Cctx Q same (TCctx A))
    (indexedSemanticContextFunctor (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A) (indexedContextNativeEvaluationIso (R := R) P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A)
    (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T D))
    (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T E)) w

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.PolynomialIndexedProperContextExample

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.SetTheory
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams RichProperWholeFixture

/-- The same original shared nullary-parameter sort at the actual source. -/
def originalSharedSourceName : SharedSourceNames finiteSpec finiteSpec.shape rfl false :=
  ⟨⟨⟨false,true,OneEdge.step⟩,rfl⟩,⟨ActualModelExamples.SortName.parameter,⟨false,rfl⟩⟩⟩

/-- The same shared occurrence at its actual target still tests the original
source declaration, rather than a newly chosen target symbol. -/
def originalSharedTargetName : SharedTargetNames finiteSpec finiteSpec.shape rfl true :=
  ⟨⟨⟨false,true,OneEdge.step⟩,rfl⟩,⟨ActualModelExamples.SortName.parameter,⟨false,rfl⟩⟩⟩

/-- The same independent state parameter of the original rich whole input. -/
def originalParameterName : ParameterNames finiteSpec finiteSpec.shape rfl true := ⟨(),rfl⟩

/-- The original shared-source membership test holds in the actual proper
context and fails for that same name when its declarations are removed. -/
theorem original_sharedSource_membership_pair :
    originalSharedSourceName ∈ sharedSourceNamesKept finiteSpec properU finiteSpec.shape rfl false ∧
      originalSharedSourceName ∉ sharedSourceNamesKept finiteSpec
        (fun v => empty (diagramPresentation finiteSpec v)) finiteSpec.shape rfl false := by
  constructor
  · change Declaration.sort ActualModelExamples.SortName.parameter ∈ (properU false).declarations
    exact NaturalInterpretationContextExamples.sort_mem_properContext _
  · change Declaration.sort ActualModelExamples.SortName.parameter ∉
      (empty (diagramPresentation finiteSpec false)).declarations
    exact Set.notMem_empty _

/-- The shared-target membership test uses that same actual original source
sort, and rejects removing it from the original source context. -/
theorem original_sharedTarget_membership_pair :
    originalSharedTargetName ∈ sharedTargetNamesKept finiteSpec properU finiteSpec.shape rfl true ∧
      originalSharedTargetName ∉ sharedTargetNamesKept finiteSpec
        (fun v => empty (diagramPresentation finiteSpec v)) finiteSpec.shape rfl true := by
  constructor
  · change Declaration.sort ActualModelExamples.SortName.parameter ∈ (properU false).declarations
    exact NaturalInterpretationContextExamples.sort_mem_properContext _
  · change Declaration.sort ActualModelExamples.SortName.parameter ∉
      (empty (diagramPresentation finiteSpec false)).declarations
    exact Set.notMem_empty _

/-- The same independent parameter is retained in the actual proper context
and is rejected by the same original-name test for the empty context. -/
theorem original_parameter_membership_pair :
    originalParameterName ∈ parameterNamesKept finiteSpec properU finiteSpec.shape rfl true ∧
      originalParameterName ∉ parameterNamesKept finiteSpec
        (fun v => empty (diagramPresentation finiteSpec v)) finiteSpec.shape rfl true := by
  constructor
  · change Declaration.sort ActualModelExamples.SortName.state ∈ (properU true).declarations
    exact NaturalInterpretationContextExamples.sort_mem_properContext _
  · change Declaration.sort ActualModelExamples.SortName.state ∉
      (empty (diagramPresentation finiteSpec true)).declarations
    exact Set.notMem_empty _

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.PolynomialIndexedProperContextExample

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.PolynomialIndexedProperContextExample

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.SetTheory
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams RichProperWholeFixture

/-- The original single-index rich family, without changing its finite input. -/
private abbrev properFamily := fun _ : Discrete PUnit.{1} => finiteSpec
/-- The same original finite two-vertex rich shape. -/
private abbrev properShape := finiteSpec.shape
/-- The original common-shape identification for that constant family. -/
private abbrev properSame := fun _ : Discrete PUnit.{1} => (rfl : finiteSpec.shape = properShape)
/-- The original constant theory/name index, before context restriction. -/
private abbrev properIndex := constantOriginalDiagramIndex finiteSpec (Discrete PUnit.{1})

/-- The same independently supplied rich whole diagram at its original index. -/
def originalIndexedDiagram : IndexedSemanticDiagram properFamily (R := ℤ) :=
  ⟨Discrete.mk PUnit.unit, diagram⟩

/-- The actual indexed context family is the same existing rich selected
finite specification, with all original retained primitive/root obligations. -/
def properContextFamily := indexedDiagramContextSpecs properFamily (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts) (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport)

/-- Instantiate the constructed all-Hom native context functor at the same
nonempty-Law proper fixture and its original supported coherence trees. -/
def properNativeContextFunctor := indexedSemanticContextFunctor (R := ℤ) properFamily properShape properSame properIndex (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts) (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport) properOriginalContextInput

/-- The actual native object action recovers the same complete original
context diagram, before any target syntax object is supplied. -/
theorem proper_context_native_object :
    letI := indexedSemanticGroupoid (R := ℤ) properFamily properShape properSame properIndex
    letI := indexedSemanticGroupoid (R := ℤ) (indexedDiagramContextSpecs properFamily (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts) (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport)) properShape properSame (indexedContextOriginalDiagramIndex properFamily properShape properSame properIndex (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts) (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport) properOriginalContextInput)
    properNativeContextFunctor.obj originalIndexedDiagram =
      (⟨Discrete.mk PUnit.unit, contextDiagram⟩ : IndexedSemanticDiagram properContextFamily (R := ℤ)) := by
  letI := indexedSemanticGroupoid (R := ℤ) properFamily properShape properSame properIndex
  letI := indexedSemanticGroupoid (R := ℤ) (indexedDiagramContextSpecs properFamily (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts) (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport)) properShape properSame (indexedContextOriginalDiagramIndex properFamily properShape properSame properIndex (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts) (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport) properOriginalContextInput)
  rfl

/-- Tag the same original full arithmetic quote; this is the source tree,
not a replacement for any actual heterogeneous target substitution. -/
def originalIndexedRoot : RuleCandidate (indexedDiagramRules properFamily ℤ) none :=
  indexedDiagramQuoteCandidate properFamily ℤ
    (⟨Discrete.mk PUnit.unit, diagram.toCandidate⟩ : IndexedDiagramCandidate properFamily ℤ)

/-- The same indexed original quote evaluates to the original whole array. -/
theorem originalIndexedRoot_eval : originalIndexedRoot.eval =
    (⟨Discrete.mk PUnit.unit, diagram.toCandidate⟩ : IndexedDiagramCandidate properFamily ℤ) :=
  indexedDiagramQuoteCandidate_eval properFamily ℤ _

/-- The proper target is generated by the same actual original heterogeneous
substitution, including its original differently sized retained primitive trees. -/
def properContextRoot : RuleCandidate (indexedDiagramRules properContextFamily ℤ) none :=
  (indexedDiagramContextSubstitution (R := ℤ) properFamily (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts) (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport)).candidate
    (indexedDiagramContextRuleData (R := ℤ) properFamily (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts) (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport))
    (indexedDiagramContextSubstitution_sound (R := ℤ) properFamily (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts) (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport)) originalIndexedRoot

/-- The same actual indexed target tree returns every retained coefficient,
parameter and unit inverse of the existing independently constructed target. -/
theorem properContextRoot_eval : properContextRoot.eval =
    (⟨Discrete.mk PUnit.unit, contextDiagram.toCandidate⟩ : IndexedDiagramCandidate properContextFamily ℤ) := by
  let value : IndexedDiagramCandidate properFamily ℤ → IndexedDiagramCandidate properContextFamily ℤ :=
    fun c => ⟨c.1, diagramContextCandidate finiteSpec properU pathTrees proper_closed
      fixedSorts fixedTotals fixedQuantities extraSupport unitSupport c.2.toSemantic⟩
  have first : properContextRoot.eval = value originalIndexedRoot.eval :=
    indexedDiagramContextSubstitution_candidate (R := ℤ) properFamily (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts) (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport) originalIndexedRoot
  have second := congrArg value originalIndexedRoot_eval
  have third := congrArg
    (fun D : SemanticDiagram finiteSpec ℤ =>
      (⟨Discrete.mk PUnit.unit, diagramContextCandidate finiteSpec properU pathTrees proper_closed
        fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D⟩ :
          IndexedDiagramCandidate properContextFamily ℤ)) diagram.toCandidate_toSemantic
  exact first.trans (second.trans third)

/-- Native evaluation of the same substituted indexed tree returns the
same full rich context model, retaining its nonlinear primitive and Law data. -/
theorem properContextRoot_native :
    indexedCandidateObject (R := ℤ) properContextFamily properContextRoot.eval =
      (⟨Discrete.mk PUnit.unit, contextDiagram⟩ : IndexedSemanticDiagram properContextFamily (R := ℤ)) := by
  rw [properContextRoot_eval]
  exact congrArg
    (fun E : SemanticDiagram contextSpec ℤ =>
      (⟨Discrete.mk PUnit.unit,E⟩ : IndexedSemanticDiagram properContextFamily (R := ℤ)))
    contextDiagram.toCandidate_toSemantic

/-- The same rich proper input instantiates the whole all-word native
naturality square, with no completed target action or equivalence input. -/
def properAllWordNativeNaturality := indexedContextNativeEvaluationIso (R := ℤ) properFamily properShape properSame properIndex (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts) (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport) properOriginalContextInput

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.PolynomialIndexedProperContextExample

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.PolynomialIndexedMixedContextExample

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.SetTheory
  SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedMixedFixture PolynomialIndexedMixedIndex PolynomialIndexedMixedNativeExample
  PolynomialIndexedMixedContextInputExample

/-- Use the original translation-index inverses in the full-context mixed-word consumer. -/
local instance : Groupoid.{0} Bool := twoIndexGroupoid
/-- Resolve the full-context theory-index functors in the category of those original comparisons. -/
local instance : Category.{0} Bool := twoIndexGroupoid.toCategory

/-- The same two original diagrams are restricted in their actual full
contexts, using the original stored fiber trees and original product support. -/
def mixedContextFamily := indexedDiagramContextSpecs spec fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport

/-- The actual full-context theory, rank and name index is derived from the same original index. -/
def mixedContextIndex := indexedContextOriginalDiagramIndex spec shape (fun _ => rfl) originalIndex fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport contextInput

/-- Evaluate the mixed word with the original cross-index native Hom composition. -/
local instance : Groupoid (IndexedSemanticDiagram spec (R := ℤ)) :=
  indexedSemanticGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex
/-- Use the original full vertex-GL comparisons as Hom labels of the arithmetic word. -/
local instance : Groupoid (IndexedDiagramCandidate spec ℤ) :=
  indexedCandidateGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex
/-- Compose the restricted native comparisons using the index derived from the original context input. -/
local instance : Groupoid (IndexedSemanticDiagram mixedContextFamily (R := ℤ)) :=
  indexedSemanticGroupoid (R := ℤ) mixedContextFamily shape (fun _ => rfl) mixedContextIndex
/-- Use the restricted full-GL Hom labels for substitution of the same original comparison word. -/
local instance : Groupoid (IndexedDiagramCandidate mixedContextFamily ℤ) :=
  indexedCandidateGroupoid (R := ℤ) mixedContextFamily shape (fun _ => rfl) mixedContextIndex

/-- The actual same-input full-context native action is constructed from
its original raw representative and proof-tree support, not supplied as input. -/
def mixedNativeContextFunctor := indexedSemanticContextFunctor (R := ℤ) spec shape (fun _ => rfl) originalIndex fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport contextInput

/-- The same original arithmetic trees are actually substituted in the
full context; the original comparison-word action uses that same functor. -/
def mixedSyntaxContextFunctor := indexedContextSyntaxFunctor (R := ℤ) spec shape (fun _ => rfl) originalIndex fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport contextInput

/-- Apply actual context substitution to the very same accepted mixed word. -/
def mixedContextWord := mixedSyntaxContextFunctor.map
  PolynomialIndexedMixedWordExample.mixedComparisonWord

/-- The reverse is the inverse of this very same substituted word. -/
def mixedInverseContextWord := Groupoid.inv mixedContextWord

/-- Substitution of the original inverse word is this same inverse word. -/
theorem mixed_context_inverse_is_same_word :
    mixedSyntaxContextFunctor.map PolynomialIndexedMixedWordExample.mixedInverseComparisonWord =
      mixedInverseContextWord := by
  apply (cancel_mono mixedContextWord).1
  change mixedSyntaxContextFunctor.map (Groupoid.inv PolynomialIndexedMixedWordExample.mixedComparisonWord) ≫
      mixedSyntaxContextFunctor.map PolynomialIndexedMixedWordExample.mixedComparisonWord =
    Groupoid.inv (mixedSyntaxContextFunctor.map PolynomialIndexedMixedWordExample.mixedComparisonWord) ≫
      mixedSyntaxContextFunctor.map PolynomialIndexedMixedWordExample.mixedComparisonWord
  rw [← CategoryTheory.Functor.map_comp, Groupoid.inv_comp, CategoryTheory.Functor.map_id,
    Groupoid.inv_comp]

/-- Recover the whole native Hom from that actual substituted word and its
actual substituted endpoints, including both endpoint inverse families. -/
def mixedContextWordNative := indexedContextQuotedNativeHom (R := ℤ) spec shape (fun _ => rfl) originalIndex fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport contextInput
  PolynomialIndexedMixedWordExample.sourceDiagram PolynomialIndexedMixedWordExample.targetDiagram
  PolynomialIndexedMixedWordExample.mixedComparisonWord

/-- The same old mixed comparison, rather than a separately supplied context
comparison, is recovered by actual whole-word evaluation and naturality. -/
theorem mixed_context_word_native :
    letI := indexedSemanticGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex
    letI := indexedSemanticGroupoid (R := ℤ) (indexedDiagramContextSpecs spec fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport) shape (fun _ => rfl) (indexedContextOriginalDiagramIndex spec shape (fun _ => rfl) originalIndex fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport contextInput)
    mixedContextWordNative = mixedNativeContextFunctor.map mixedNativeComparison := by
  letI := indexedSemanticGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex
  letI := indexedSemanticGroupoid (R := ℤ) (indexedDiagramContextSpecs spec fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport) shape (fun _ => rfl) (indexedContextOriginalDiagramIndex spec shape (fun _ => rfl) originalIndex fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport contextInput)
  exact (indexedContextQuotedNativeHom_evaluation (R := ℤ) spec shape (fun _ => rfl) originalIndex fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport contextInput
    PolynomialIndexedMixedWordExample.sourceDiagram PolynomialIndexedMixedWordExample.targetDiagram
    PolynomialIndexedMixedWordExample.mixedComparisonWord).trans
    (congrArg mixedNativeContextFunctor.map PolynomialIndexedMixedWordExample.mixedComparisonWord_evaluation)

/-- On all algebras and every retained original sort, the actual substituted
word reads the same original whole source/target Iso. These are the same
swap/minus-one and identity/plus-one endpoints of the original example. -/
theorem mixed_context_word_original_points :
    letI := indexedSemanticGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex
    letI := indexedSemanticGroupoid (R := ℤ) (indexedDiagramContextSpecs spec fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport) shape (fun _ => rfl) (indexedContextOriginalDiagramIndex spec shape (fun _ => rfl) originalIndex fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport contextInput)
    ∀ (v : shape.Vertex) (K : Type) [CommRing K] [Algebra ℤ K]
    (p : PolynomialIndexedPoints.Points K
      (PolynomialIndexedOriginalDiagrams.totalAtShape (mixedContextFamily false) shape rfl
        (mixedNativeContextFunctor.obj PolynomialIndexedMixedWordExample.sourceDiagram).2 v)),
    indexedContextPointsForget spec shape (fun _ => rfl) fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport
      PolynomialIndexedMixedWordExample.targetDiagram K v
      (PolynomialIndexedPoints.map K (mixedContextWordNative.vertexIso v).hom p) =
      PolynomialIndexedPoints.map K (mixedNativeComparison.vertexIso v).hom
        (indexedContextPointsForget spec shape (fun _ => rfl) fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport
          PolynomialIndexedMixedWordExample.sourceDiagram K v p) := by
  letI := indexedSemanticGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex
  letI := indexedSemanticGroupoid (R := ℤ) (indexedDiagramContextSpecs spec fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport) shape (fun _ => rfl) (indexedContextOriginalDiagramIndex spec shape (fun _ => rfl) originalIndex fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport contextInput)
  intro v K inst alg p
  rw [mixed_context_word_native]
  exact indexedContextVertexIso_points (R := ℤ) spec shape (fun _ => rfl) originalIndex fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport contextInput mixedNativeComparison v K p

/-- The same actual full-support input instantiates the all-word native
naturality square used above, with original q/κ and both inverse endpoints. -/
def mixedAllWordNativeNaturality := indexedContextNativeEvaluationIso (R := ℤ) spec shape (fun _ => rfl) originalIndex fullU fiberPathTrees fiberPathClosed fiberFixedSorts fiberFixedTotals fiberFixedQuantities fiberExtraSupport fiberUnitSupport contextInput

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.PolynomialIndexedMixedContextExample
