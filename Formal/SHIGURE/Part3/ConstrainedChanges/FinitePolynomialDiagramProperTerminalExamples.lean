import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminals
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperSupport
import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonMatrixExamples

/-! # Proper and mixed contexts for the indexed diagrams of Theorem 8.6

A proper context retains the original quantity and drops the observation.
The mixed context transports a comparison word between distinct indices.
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
/-- Shape for the restriction test of Theorem 8.6. The constant two-vertex family keeps the same
diagram as the context drops the observation and retains the quantity. -/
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
