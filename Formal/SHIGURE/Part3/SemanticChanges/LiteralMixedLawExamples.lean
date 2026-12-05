import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPrimitiveLawEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPartialReadoutExamples

/-! # Actual generated Laws on independent partial-quantity and observation data

The source state is Bool × Bool, the target state is Bool, and the raw map
is first projection. The three negative target choices still assemble, but
fail their own generated domain, partial-value, or observation Law.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedLawExamples

open CategoryTheory LiteralMixed

/-- The existing endpoint theory for the actual partial-value and observation Law examples. -/
private abbrev P := LiteralMixedPartialExamples.endpointTheory
/-- The prescribed fixed Bool structure for the actual Law examples. -/
private abbrev D := NameOnlyBasicExamples.fixedData
/-- The independent source model whose proper domain tests forward preservation. -/
private abbrev A := LiteralMixedPartialExamples.source

/-- The original identity fixed-theory arrow for the independent endpoints. -/
def arrow : P ⟶ P := 𝟙 P

/-- The actual identity interpretation, used as a compatible representative. -/
def interpretation : Interpretation P.theory P.theory := Interpretation.identity P.theory

/-- This representative is exactly the original quotient arrow. -/
theorem interpretation_eq : Theory.ofInterpretation interpretation = ClosedFixedTheory.Hom.theoryHom arrow := rfl

/-- Each example uses an actual generated Law of Construction 7.5. -/
def generatedLaw (j : PrimitiveLawIndex P.theory.signature) : Law (signature P P arrow) :=
  preservationLawFor arrow interpretation interpretation_eq j

/-- The completed raw maps are the original identity/value and first-projection/state functions. -/
theorem projection_completion (domain value : Bool) (observe : Bool → Bool) :
    completeHFor arrow D A (LiteralMixedPartialExamples.target domain value observe)
      (LiteralMixedPartialExamples.rawH domain value observe) interpretation interpretation_eq =
        LiteralMixedPartialExamples.projection := by
  funext s x
  cases s with
  | false =>
    change completeMaps arrow D A (LiteralMixedPartialExamples.target domain value observe)
      (LiteralMixedPartialExamples.rawH domain value observe) false x = x
    erw [completeMaps_fixed arrow D A (LiteralMixedPartialExamples.target domain value observe)
      (LiteralMixedPartialExamples.rawH domain value observe) () x]
    rfl
  | true =>
    change completeMaps arrow D A (LiteralMixedPartialExamples.target domain value observe)
      (LiteralMixedPartialExamples.rawH domain value observe) true x = x.1
    erw [completeMaps_variable arrow D A (LiteralMixedPartialExamples.target domain value observe)
      (LiteralMixedPartialExamples.rawH domain value observe) LiteralMixedPartialExamples.stateSort x]
    rfl

/-- An original identity replacement evaluates exactly the original complete primitive graph. -/
theorem identityOperation_evaluates_iff (B : Structure P.theory.signature)
    (op : Operation P.theory.signature) (xs : Assignment B.carrier op.arity.inputs)
    (y : B.carrier op.arity.output) :
    (interpretation.translation.operation op).Evaluates B (xs.mapSorts interpretation.onSort) y ↔ B.Graph op xs y := by
  apply Term.evaluates_app_at
  intro s v
  exact (Term.evaluates_var_iff _ _ _ _).mpr (Assignment.mapSorts_apply interpretation.onSort xs v)

/-- The actual generated source-domain Law holds for the proper-to-full domain projection. -/
theorem domainLaw_positive :
    (generatedLaw (.partialDomain ())).Holds (LiteralMixedPartialExamples.mixed true false id) := by
  apply (partialDomainLaw_holds_iff arrow D A _ _ interpretation interpretation_eq ()).mpr
  intro xs member
  rfl

/-- The actual partial-value Law also holds, only on its proper source domain. -/
theorem partialValueLaw_positive :
    (generatedLaw (.partialValue ())).Holds (LiteralMixedPartialExamples.mixed true false id) := by
  apply (partialValueLaw_holds_iff arrow D A _ _ interpretation interpretation_eq ()).mpr
  intro xs
  erw [projection_completion true false id, identityOperation_evaluates_iff]
  exact ((LiteralMixedPartialExamples.targetStructure true false id).graph_partial_iff () _ _).mpr
    ⟨rfl, rfl⟩

/-- The generated total-observation Law is the existing independently specified observation equation. -/
theorem observationLaw_holds_iff (domain value : Bool) (observe : Bool → Bool) :
    (generatedLaw (.total .observe)).Holds (LiteralMixedPartialExamples.mixed domain value observe) ↔
      ∀ x : Bool × Bool,
        (LiteralMixedPartialExamples.targetObserved domain value observe).observe ()
          (LiteralMixedPartialExamples.projection true x) =
            LiteralMixedPartialExamples.sourceObserved.observe () x := by
  change (preservationLawFor arrow interpretation interpretation_eq (.total .observe)).Holds _ ↔ _
  erw [totalLaw_holds_iff arrow D A (LiteralMixedPartialExamples.target domain value observe)
    (LiteralMixedPartialExamples.rawH domain value observe) interpretation interpretation_eq .observe,
    projection_completion domain value observe]
  constructor
  · intro holds x
    have graph := (identityOperation_evaluates_iff (LiteralMixedPartialExamples.targetStructure domain value observe) (.total .observe)
      ((Assignment.cons (X := LiteralMixedPartialExamples.sourceCarrier) (s := true) x Assignment.empty).map LiteralMixedPartialExamples.projection) _).mp
        (holds (Assignment.cons (X := LiteralMixedPartialExamples.sourceCarrier) (s := true) x Assignment.empty))
    exact ((LiteralMixedPartialExamples.targetStructure domain value observe).graph_total_iff .observe _ _).mp graph
  · intro holds xs
    erw [identityOperation_evaluates_iff]
    exact ((LiteralMixedPartialExamples.targetStructure domain value observe).graph_total_iff .observe _ _).mpr
      (holds xs.head)

/-- The independently chosen positive observations satisfy the actual sixth preservation equation. -/
theorem observationLaw_positive :
    (generatedLaw (.total .observe)).Holds (LiteralMixedPartialExamples.mixed true false id) :=
  (observationLaw_holds_iff true false id).mpr (fun _ => rfl)

/-- Empty target definedness makes the actual generated domain Law false. -/
theorem empty_target_domain_rejects_law :
    ¬ (generatedLaw (.partialDomain ())).Holds (LiteralMixedPartialExamples.mixed false false id) := by
  intro holds
  have condition := (partialDomainLaw_holds_iff arrow D A _ _ interpretation interpretation_eq ()).mp holds
  let xs : Assignment LiteralMixedPartialExamples.sourceCarrier [true, false] :=
    Assignment.cons (false, true) (Assignment.cons false Assignment.empty)
  have bad := condition xs (show xs ∈ A.model.obj.partialDomain () from rfl)
  exact Bool.noConfusion bad

/-- Changing the independent partial value makes its actual Law false despite a full target domain. -/
theorem changed_partial_value_rejects_law :
    ¬ (generatedLaw (.partialValue ())).Holds (LiteralMixedPartialExamples.mixed true true id) := by
  intro holds
  have condition := (partialValueLaw_holds_iff arrow D A _ _ interpretation interpretation_eq ()).mp holds
  let xs : LiteralMixedPartialExamples.sourceStructure.partialDomain () :=
    ⟨Assignment.cons (false, true) (Assignment.cons false Assignment.empty), rfl⟩
  have graph := condition xs
  erw [projection_completion true true id, identityOperation_evaluates_iff] at graph
  have bad := ((LiteralMixedPartialExamples.targetStructure true true id).graph_partial_iff () _ _).mp graph
  exact Bool.noConfusion bad.2

/-- Changing only the observation makes the actual generated sixth Law false at a true readout. -/
theorem changed_observation_rejects_law :
    ¬ (generatedLaw (.total .observe)).Holds
      (LiteralMixedPartialExamples.mixed true false (fun _ => false)) := by
  intro holds
  have bad := (observationLaw_holds_iff true false (fun _ => false)).mp holds (true, false)
  exact Bool.noConfusion bad

/-- The actual partial-quantity declaration names the same primitive operation used in both partial Laws. -/
theorem partial_quantity_operation :
    LiteralMixedPartialExamples.partialQuantity.operation = Operation.partialOp () := rfl

end SHIGURE.SemanticChanges.LiteralMixedLawExamples
