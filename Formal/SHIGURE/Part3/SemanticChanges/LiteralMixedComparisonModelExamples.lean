import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedCanonicalPreservation
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedLawExamples

/-! # Canonical actual comparison models and independent failing raw maps

The first projection preserves all primitives of the independently supplied
partial-quantity and observation models. It therefore constructs a model of
the canonical quotient-indexed comparison theory. The three changed targets
fail that same canonical theory on their unchanged raw assemblies.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedComparisonModelExamples

open CategoryTheory LiteralMixed LiteralMixedLawExamples

/-- The existing endpoint theory used for the canonical comparison-model examples. -/
private abbrev P := LiteralMixedPartialExamples.endpointTheory
/-- The prescribed fixed Bool structure in the comparison-model examples. -/
private abbrev D := NameOnlyBasicExamples.fixedData
/-- The independent source model with a proper partial domain. -/
private abbrev A := LiteralMixedPartialExamples.source
/-- The independent target model with full domain and the original observation. -/
private abbrev B := LiteralMixedPartialExamples.target true false id
/-- The original noninjective projection used by the canonical model examples. -/
private abbrev H := LiteralMixedPartialExamples.rawH true false id

/-- All original primitive conditions are generated for the independently specified noninjective raw projection. -/
theorem original_preserves :
    PrimitivePreserves interpretation A.model B.model (completeHFor arrow D A B H interpretation interpretation_eq) := by
  rw [projection_completion true false id]
  refine {
    total := ?_
    relation := ?_
    partialDomain := ?_
    partialValue := ?_
    quantity := ?_ }
  · intro n xs
    rw [identityOperation_evaluates_iff]
    exact (B.model.obj.graph_total_iff n _ _).mpr
      (LiteralMixedPartialExamples.preservingProjection.total_comm n xs).symm
  · intro r xs member
    exact True.intro
  · intro p xs member
    rfl
  · intro p xs
    rw [identityOperation_evaluates_iff]
    exact (B.model.obj.graph_partial_iff p _ _).mpr ⟨rfl, rfl⟩
  · intro q xs
    rw [identityOperation_evaluates_iff]
    exact (B.model.obj.graph_quantity_iff q _ _).mpr
      (LiteralMixedPartialExamples.preservingProjection.quantity_comm q xs).symm

/-- The chosen quotient representative also preserves exactly the same original completed raw maps. -/
theorem canonical_preserves :
    PrimitivePreserves (representative arrow) A.model B.model (completeH arrow D A B H) :=
  (primitivePreserves_compatible_iff arrow D A B H interpretation interpretation_eq).mp original_preserves

/-- An actual canonical comparison model with independent source/target and noninjective H. -/
def model : Model (comparisonTheory P P arrow) :=
  assembleComparisonModel arrow D A B H canonical_preserves

/-- Its entire underlying structure is the independently assembled partial/observation example. -/
theorem model_obj : model.obj = LiteralMixedPartialExamples.mixed true false id := rfl

/-- Reading the source of the actual canonical model recovers the complete original source model. -/
theorem model_source : comparisonLeftEndpoint arrow model = A.model :=
  assembleComparisonModel_left arrow D A B H canonical_preserves

/-- Reading the target recovers the whole independently specified target model. -/
theorem model_target : comparisonRightEndpoint arrow model = B.model :=
  assembleComparisonModel_right arrow D A B H canonical_preserves

/-- The actual model has exactly the independently prescribed fixed structure. -/
def fixedModel : FixedModel (comparisonTheory P P arrow) (sharedNames P P arrow) D :=
  assembleComparisonFixedModel arrow D A B H canonical_preserves

/-- The fixed model still has the same whole independent raw assembly. -/
theorem fixedModel_obj : fixedModel.model.obj = LiteralMixedPartialExamples.mixed true false id := rfl

/-- Its actual added H operation returns the original first projection at every state. -/
theorem model_H_readout (x : Bool × Bool) :
    cast (right_carrier D A B
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom arrow) LiteralMixedPartialExamples.stateSort.val))
      (model.obj.total (.inr LiteralMixedPartialExamples.stateSort)
        (Assignment.cons
          (cast (left_carrier D A B LiteralMixedPartialExamples.stateSort.val).symm x) Assignment.empty)) = x.1 :=
  LiteralMixedPartialExamples.mixed_projection true false id x

/-- Example helper: canonical theory satisfaction supplies every actual Law of the compatible identity interpretation. -/
private theorem canonical_implies_law (domain value : Bool) (observe : Bool → Bool)
    (holds : (comparisonTheory P P arrow).Holds (LiteralMixedPartialExamples.mixed domain value observe))
    (j : PrimitiveLawIndex P.theory.signature) :
    (generatedLaw j).Holds (LiteralMixedPartialExamples.mixed domain value observe) := by
  have original := (comparisonTheoryFor_holds_iff_canonical arrow D A
    (LiteralMixedPartialExamples.target domain value observe)
    (LiteralMixedPartialExamples.rawH domain value observe) interpretation interpretation_eq).mpr holds
  exact ((comparisonTheoryFor_holds_iff arrow interpretation interpretation_eq _).mp original).2 j

/-- The canonical actual theory rejects an independently empty target partial domain. -/
theorem bad_domain_not_canonical :
    ¬ (comparisonTheory P P arrow).Holds (LiteralMixedPartialExamples.mixed false false id) := by
  intro holds
  exact empty_target_domain_rejects_law (canonical_implies_law false false id holds (.partialDomain ()))

/-- The canonical theory rejects the changed partial value despite unchanged full target definedness. -/
theorem bad_partial_value_not_canonical :
    ¬ (comparisonTheory P P arrow).Holds (LiteralMixedPartialExamples.mixed true true id) := by
  intro holds
  exact changed_partial_value_rejects_law (canonical_implies_law true true id holds (.partialValue ()))

/-- The canonical theory also rejects the independently changed observation. -/
theorem bad_observation_not_canonical :
    ¬ (comparisonTheory P P arrow).Holds
      (LiteralMixedPartialExamples.mixed true false (fun _ => false)) := by
  intro holds
  exact changed_observation_rejects_law
    (canonical_implies_law true false (fun _ => false) holds (.total .observe))

end SHIGURE.SemanticChanges.LiteralMixedComparisonModelExamples
