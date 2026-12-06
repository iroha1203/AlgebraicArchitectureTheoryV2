import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperSupport

/-! # Whole terminals of a rich proper finite polynomial diagram

The original independent models determine a semantic diagram with its fixed
reducts, retained parameter, extra equation and unit. Its whole arithmetic
quote is transported by the original heterogeneous context substitution;
evaluation recovers the same proper native diagram and all retained edge maps.

## Implementation notes

Scalar conditions use the original polynomial and coordinate readouts.
The existing whole-diagram evaluation, full comparison-word transport and
coefficient/context APIs supply the native connections. Positive and negative
retention instances use this same input and its omitted observation.
-/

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
