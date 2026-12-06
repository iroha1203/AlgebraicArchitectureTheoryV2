import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramDataExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramNaturality

/-! # Whole original quotient completions with nonidentity λ, state and α

The original Boolean models carry independent constant-false and constant-true
noninvertible changes. Their theory comparison swaps the actual sorts and
their state comparison negates the actual states. Those same components enter
the full primitive quotient completion, including the original fixed α.

Implementation notes: the ordinary parallel diagrams are generated from the
original independently supplied H. Both primitive completion data and their
Laws are explicitly constructed; no completed comparison is an input field.
The whole quotient reader is used on every edge and both inverse directions
are consumed on all original and actual comparisons.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PrimitiveQuotientCompletionExamples
open CategoryTheory CategoryTheory.Limits SemanticChanges PrimitiveDiagramDataExamples
open SetTotalIsoExamples TotalComparisonSquareBasicExamples

/-- The original all-edge parallel diagram generated from the independent native H. -/
def nativeDiagram (h : booleanTotal ⟶ booleanTotal) : WalkingParallelPair ⥤ TotalModel :=
  (parallelData h).toFunctor (parallel_base_laws h) (parallel_state_laws h)

/-- Every original edge is retained as a whole primitive quotient class, without a representative choice. -/
def quotientDiagram (h : booleanTotal ⟶ booleanTotal) : PrimitiveQuotientDiagramData (J := WalkingParallelPair) :=
  readPrimitiveQuotientDiagram (nativeDiagram h)

/-- The original quotient identity and composite equations hold for every arrow of this same native diagram. -/
theorem quotientDiagram_laws (h : booleanTotal ⟶ booleanTotal) : (quotientDiagram h).Laws :=
  readPrimitiveQuotientDiagram_laws (nativeDiagram h)

/-- Whole native evaluation restores the original edge, at every arrow including identities. -/
theorem quotientDiagram_edge (h : booleanTotal ⟶ booleanTotal) {i l : WalkingParallelPair} (f : i ⟶ l) :
    (quotientDiagram h).actualEdge f = (parallelData h).edge f :=
  PrimitiveChangeQuotient.toTotalHom_ofTotalHom ((nativeDiagram h).map f)

/-- The original constant-true diagram is the independent fixed target for both completion objects. -/
abbrev fixedDiagram := nativeDiagram changeTrue

/-- The constant-false diagram has the original nonidentity theory/state α to that fixed target. -/
def sourceData : PrimitiveQuotientCompletionData (𝟭 WalkingParallelPair) fixedDiagram where
  diagram := quotientDiagram changeFalse
  fixedIso _ := comparisons.source

/-- All original quotient equations and all original fixed κ-squares hold for the nonidentity α. -/
theorem sourceData_laws : sourceData.Laws := by
  refine ⟨quotientDiagram_laws changeFalse, ?_⟩
  intro i l f
  change (TotalComparisonData.mk comparisons.source comparisons.source).Square
    ((quotientDiagram changeFalse).actualEdge f) ((parallelData changeTrue).edge f)
  rw [quotientDiagram_edge]
  exact parallel_original_squares f

/-- The independent constant-true diagram has the identity fixed identification. -/
def targetData : PrimitiveQuotientCompletionData (𝟭 WalkingParallelPair) fixedDiagram where
  diagram := quotientDiagram changeTrue
  fixedIso _ := TotalEndpointIso.ofIso (Iso.refl booleanTotal)

/-- The complete original quotient/fixed conditions hold for the identity α on the target. -/
theorem targetData_laws : targetData.Laws := by
  refine ⟨quotientDiagram_laws changeTrue, ?_⟩
  intro i l f
  apply (TotalComparisonData.square_iff _ _ _).2
  dsimp only [targetData, CategoryTheory.Functor.id_map]
  simp only [totalEndpointIso_ofIso_toHom, Iso.refl_hom]
  change (𝟙 booleanTotal) ≫ (parallelData changeTrue).edge f =
    (quotientDiagram changeTrue).actualEdge f ≫ (𝟙 booleanTotal)
  exact (CategoryTheory.Category.id_comp ((parallelData changeTrue).edge f)).trans
    ((quotientDiagram_edge changeTrue f).symm.trans
      (CategoryTheory.Category.comp_id ((quotientDiagram changeTrue).actualEdge f)).symm)

/-- The original source primitive quotient packet is an object of the actual completion presentation. -/
def source : PrimitiveQuotientCompletion (𝟭 WalkingParallelPair) fixedDiagram := ⟨sourceData, sourceData_laws⟩

/-- The independently supplied target packet is another object of that same completion presentation. -/
def target : PrimitiveQuotientCompletion (𝟭 WalkingParallelPair) fixedDiagram := ⟨targetData, targetData_laws⟩

/-- The original nonidentity λ and state comparison satisfy every edge and fixed κ-square. -/
def originalComparison : PrimitiveQuotientCompletion.Comparison source target where
  vertexIso _ := comparisons.source
  edge f := by
    change (TotalComparisonData.mk comparisons.source comparisons.source).Square
      ((quotientDiagram changeFalse).actualEdge f) ((quotientDiagram changeTrue).actualEdge f)
    rw [quotientDiagram_edge, quotientDiagram_edge]
    exact parallel_original_squares f
  fixed q := by
    apply (TotalComparisonData.square_iff _ _ _).2
    dsimp only [PrimitiveQuotientCompletion.toTotal, PrimitiveQuotientCompletionData.totalData,
      source, target, sourceData, targetData]
    simp only [totalEndpointIso_ofIso_toHom, Iso.refl_hom]
    cases q <;> rfl

/-- The actual completion comparison reads exactly the original nonidentity theory λ at every vertex. -/
theorem originalComparison_theory (i : WalkingParallelPair) :
    (originalComparison.toSemantic.fst.iso.hom.app i).base = theorySwap.hom := rfl

/-- The same actual comparison retains the original nonidentity state value, independently of its theory swap. -/
theorem originalComparison_state (i : WalkingParallelPair) :
    (originalComparison.toSemantic.fst.iso.hom.app i).fiber.hom.onSort false false = true := rfl

/-- The original fixed α also retains the independently nonidentity theory component. -/
theorem source_fixed_theory (i : WalkingParallelPair) :
    (source.val.fixedIso i).theoryIso.hom ≠ 𝟙 booleanTheory := source_theory_nonidentity

/-- Reading after whole evaluation returns every original primitive quotient edge literally. -/
theorem source_all_quotient_edges {i l : WalkingParallelPair} (f : i ⟶ l) :
    (readPrimitiveQuotientCompletion (𝟭 WalkingParallelPair) fixedDiagram
      (lawfulPrimitiveQuotientCompletionEval (𝟭 WalkingParallelPair) fixedDiagram source)).val.diagram.edge f =
      source.val.diagram.edge f :=
  read_evaluate_primitiveQuotientCompletion_edge (𝟭 WalkingParallelPair) fixedDiagram source f

/-- Reading after whole evaluation returns every original fixed γ/state isomorphism, including the nonidentity one. -/
theorem source_all_fixed_identifications (i : WalkingParallelPair) :
    (readPrimitiveQuotientCompletion (𝟭 WalkingParallelPair) fixedDiagram
      (lawfulPrimitiveQuotientCompletionEval (𝟭 WalkingParallelPair) fixedDiagram source)).val.fixedIso i =
      source.val.fixedIso i :=
  read_evaluate_primitiveQuotientCompletion_fixed (𝟭 WalkingParallelPair) fixedDiagram source i

/-- Both inverse functors recover the complete original nonidentity comparison, including its fixed κ-equations. -/
theorem original_comparison_whole_inverse :
    PrimitiveQuotientCompletion.Comparison.ofHom
      (((primitiveQuotientDiagramEvaluationEquivalence (𝟭 WalkingParallelPair) fixedDiagram).unitIso.app source).hom ≫
        (primitiveQuotientDiagramEvaluationEquivalence (𝟭 WalkingParallelPair) fixedDiagram).inverse.map
          ((primitiveQuotientDiagramEvaluationEquivalence (𝟭 WalkingParallelPair) fixedDiagram).functor.map
            ((PrimitiveQuotientCompletion.Comparison.homEquiv source target) originalComparison)) ≫
        ((primitiveQuotientDiagramEvaluationEquivalence (𝟭 WalkingParallelPair) fixedDiagram).unitIso.app target).inv) =
      originalComparison :=
  primitiveQuotientDiagramEvaluation_comparison_roundtrip (𝟭 WalkingParallelPair) fixedDiagram originalComparison

/-- Every arbitrary actual comparison between these fixed data is also recovered whole in the opposite direction. -/
theorem every_actual_comparison_whole_inverse
    {A B : DiagramCompletion (𝟭 WalkingParallelPair) fixedDiagram} (f : A ⟶ B) :
    let e := primitiveQuotientDiagramEvaluationEquivalence (𝟭 WalkingParallelPair) fixedDiagram
    (e.counitIso.app A).inv ≫ e.functor.map (e.inverse.map f) ≫ (e.counitIso.app B).hom = f :=
  primitiveQuotientDiagramEvaluation_actual_roundtrip (𝟭 WalkingParallelPair) fixedDiagram f

/-- The independently chosen same-false fixed diagram uses the very same original nonidentity α. -/
def wrongFixedData : PrimitiveQuotientCompletionData (𝟭 WalkingParallelPair) (nativeDiagram changeFalse) where
  diagram := quotientDiagram changeFalse
  fixedIso _ := comparisons.source

/-- Invertibility of the original endpoints does not imply the new completion-Laws predicate: the native state square fails. -/
theorem wrongFixedData_not_laws : ¬ wrongFixedData.Laws := by
  intro law
  have bad := law.fixed WalkingParallelPairHom.left
  change (TotalComparisonData.mk comparisons.source comparisons.source).Square
    ((quotientDiagram changeFalse).actualEdge WalkingParallelPairHom.left) changeFalse at bad
  rw [quotientDiagram_edge] at bad
  exact negative_state_square bad

/-- The original comparison predicate rejects the same independent λ/state data when both ordinary changes stay false. -/
theorem wrong_original_comparison :
    ¬ ∃ c : PrimitiveQuotientCompletion.Comparison source source,
      ∀ i, c.vertexIso i = comparisons.source := by
  rintro ⟨c, same⟩
  have bad := c.edge WalkingParallelPairHom.left
  change (TotalComparisonData.mk (c.vertexIso WalkingParallelPair.zero) (c.vertexIso WalkingParallelPair.one)).Square
    ((quotientDiagram changeFalse).actualEdge WalkingParallelPairHom.left)
    ((quotientDiagram changeFalse).actualEdge WalkingParallelPairHom.left) at bad
  apply negative_state_square
  simpa only [same, quotientDiagram_edge] using bad

end SHIGURE.ConstrainedChanges.PrimitiveQuotientCompletionExamples
