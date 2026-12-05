import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPartialExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPrimitiveReadout
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointModels

/-! # Actual mixed partial quantities, observations, and independent H

The original source and target data are read from the actual mixed structure,
including when the target domain, partial value or observation breaks primitive
preservation. The source and target inputs remain independent.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedPartialExamples

open CategoryTheory LiteralMixed SharedPrimitiveNames

/-- The original partial quantity is outside the fixed primitive vocabulary. -/
def partialName : Nonfixed endpointTheory.names.val.onPartial :=
  ⟨(), by rintro ⟨k, _⟩; exact PEmpty.elim k⟩

/-- The observation is an original nonfixed total name with a fixed result sort. -/
def observeName : Nonfixed endpointTheory.names.val.onTotal :=
  ⟨.observe, by rintro ⟨k, bad⟩; cases bad⟩

/-- The variable state sort, which receives an actual added total map symbol. -/
def stateSort : VariableSort endpointTheory :=
  ⟨true, by rintro ⟨k, bad⟩; exact Bool.noConfusion bad⟩

/-- There is one actual fixed zero in every mixed structure, independent of both negative choices. -/
theorem mixed_fixed_zero (domain value : Bool) (observe : Bool → Bool) :
    (mixed domain value observe).total (.inl (.inl ())) Assignment.empty = false := rfl

/-- Reading the source partial domain in the mixed structure recovers the original proper subset. -/
theorem mixed_source_domain (domain value : Bool) (observe : Bool → Bool)
    (xs : Assignment sourceCarrier [true, false]) :
    writeAssignment (leftSort endpointTheory endpointTheory)
        (left_carrier NameOnlyBasicExamples.fixedData source (target domain value observe)) xs ∈
      (mixed domain value observe).partialDomain (.inr (.inl partialName)) ↔
        xs.head.1 = false :=
  assembleStructure_left_partialDomain_readout (𝟙 endpointTheory)
    NameOnlyBasicExamples.fixedData source (target domain value observe)
    (rawH domain value observe) partialName xs

/-- Reading the independent target domain retains its original whole/empty choice. -/
theorem mixed_target_domain (domain value : Bool) (observe : Bool → Bool)
    (xs : Assignment (fun _ : Bool => Bool) [true, false]) :
    writeAssignment (rightSort endpointTheory endpointTheory)
        (right_carrier NameOnlyBasicExamples.fixedData source (target domain value observe)) xs ∈
      (mixed domain value observe).partialDomain (.inr (.inr partialName)) ↔
        domain = true :=
  assembleStructure_right_partialDomain_readout (𝟙 endpointTheory)
    NameOnlyBasicExamples.fixedData source (target domain value observe)
    (rawH domain value observe) partialName xs

/-- Every actual source-domain input retains its original partial-quantity value. -/
theorem mixed_source_partial_value (domain value : Bool) (observe : Bool → Bool)
    (xs : sourceStructure.partialDomain ()) :
    cast (left_carrier NameOnlyBasicExamples.fixedData source (target domain value observe) false)
      ((mixed domain value observe).partialValue (.inr (.inl partialName))
        ⟨writeAssignment (leftSort endpointTheory endpointTheory)
          (left_carrier NameOnlyBasicExamples.fixedData source (target domain value observe)) xs.val,
          (mixed_source_domain domain value observe xs.val).mpr xs.property⟩) = false :=
  assembleStructure_left_partialValue_readout (𝟙 endpointTheory)
    NameOnlyBasicExamples.fixedData source (target domain value observe)
    (rawH domain value observe) partialName xs

/-- The entire independent target-domain subtype retains the independently chosen partial value. -/
theorem mixed_target_partial_value (domain value : Bool) (observe : Bool → Bool)
    (xs : (targetStructure domain value observe).partialDomain ()) :
    cast (right_carrier NameOnlyBasicExamples.fixedData source (target domain value observe) false)
      ((mixed domain value observe).partialValue (.inr (.inr partialName))
        ⟨writeAssignment (rightSort endpointTheory endpointTheory)
          (right_carrier NameOnlyBasicExamples.fixedData source (target domain value observe)) xs.val,
          (mixed_target_domain domain value observe xs.val).mpr xs.property⟩) = value :=
  assembleStructure_right_partialValue_readout (𝟙 endpointTheory)
    NameOnlyBasicExamples.fixedData source (target domain value observe)
    (rawH domain value observe) partialName xs

/-- The source observation remains the original first-coordinate readout in every mixed structure. -/
theorem mixed_source_observe (domain value : Bool) (observe : Bool → Bool)
    (xs : Assignment sourceCarrier [true]) :
    cast (left_carrier NameOnlyBasicExamples.fixedData source (target domain value observe) false)
      ((mixed domain value observe).total (.inl (.inr (.inl observeName)))
        (writeAssignment (leftSort endpointTheory endpointTheory)
          (left_carrier NameOnlyBasicExamples.fixedData source (target domain value observe)) xs)) =
      xs.head.1 :=
  assembleStructure_left_total_readout (𝟙 endpointTheory)
    NameOnlyBasicExamples.fixedData source (target domain value observe)
    (rawH domain value observe) observeName xs

/-- The original target observation is retained independently, including the failing constant choice. -/
theorem mixed_target_observe (domain value : Bool) (observe : Bool → Bool)
    (xs : Assignment (fun _ : Bool => Bool) [true]) :
    cast (right_carrier NameOnlyBasicExamples.fixedData source (target domain value observe) false)
      ((mixed domain value observe).total (.inl (.inr (.inr observeName)))
        (writeAssignment (rightSort endpointTheory endpointTheory)
          (right_carrier NameOnlyBasicExamples.fixedData source (target domain value observe)) xs)) =
      observe xs.head :=
  assembleStructure_right_total_readout (𝟙 endpointTheory)
    NameOnlyBasicExamples.fixedData source (target domain value observe)
    (rawH domain value observe) observeName xs

/-- The actual added map, on an original state, reads exactly the independently chosen projection. -/
theorem mixed_projection (domain value : Bool) (observe : Bool → Bool) (x : Bool × Bool) :
    cast (right_carrier NameOnlyBasicExamples.fixedData source (target domain value observe)
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom (𝟙 endpointTheory)) stateSort.val))
      ((mixed domain value observe).total (.inr stateSort)
        (Assignment.cons
          (cast (left_carrier NameOnlyBasicExamples.fixedData source
            (target domain value observe) stateSort.val).symm x) Assignment.empty)) = x.1 := by
  unfold mixed
  rw [assembleStructure_map_readout]
  simp only [Assignment.head_cons, cast_cast, cast_eq]
  rfl

/-- An empty target partial domain stays empty in the actual mixed structure. -/
theorem mixed_bad_domain (xs : Assignment (fun _ : Bool => Bool) [true, false]) :
    writeAssignment (rightSort endpointTheory endpointTheory)
        (right_carrier NameOnlyBasicExamples.fixedData source (target false false id)) xs ∉
      (mixed false false id).partialDomain (.inr (.inr partialName)) := by
  rw [mixed_target_domain]
  exact Bool.noConfusion

/-- Every positive or negative choice recovers the whole independent source structure. -/
theorem mixed_source_reduct (domain value : Bool) (observe : Bool → Bool) :
    (leftNames endpointTheory endpointTheory (𝟙 endpointTheory)).val.restrict
      (mixed domain value observe) = sourceStructure :=
  left_reduct (𝟙 endpointTheory) NameOnlyBasicExamples.fixedData source
    (target domain value observe) (rawH domain value observe)

/-- The whole independently changed target is recovered, including its domain, value and observation. -/
theorem mixed_target_reduct (domain value : Bool) (observe : Bool → Bool) :
    (rightNames endpointTheory endpointTheory (𝟙 endpointTheory)).val.restrict
      (mixed domain value observe) = targetStructure domain value observe :=
  right_reduct (𝟙 endpointTheory) NameOnlyBasicExamples.fixedData source
    (target domain value observe) (rawH domain value observe)

/-- All independent choices form an actual fixed model of the two endpoint Law families. -/
def endpointMixed (domain value : Bool) (observe : Bool → Bool) :=
  assembleEndpointFixedModel (𝟙 endpointTheory) NameOnlyBasicExamples.fixedData source
    (target domain value observe) (rawH domain value observe)

/-- Its whole underlying structure is the original raw mixed assembly. -/
theorem endpointMixed_obj (domain value : Bool) (observe : Bool → Bool) :
    (endpointMixed domain value observe).model.obj = mixed domain value observe := rfl

/-- The actual fixed model contains the prescribed full fixed structure once. -/
theorem endpointMixed_fixed (domain value : Bool) (observe : Bool → Bool) :
    (sharedNames endpointTheory endpointTheory (𝟙 endpointTheory)).val.restrict
      (endpointMixed domain value observe).model.obj = NameOnlyBasicExamples.fixedData :=
  (endpointMixed domain value observe).fixed

/-- Original source-model readback includes its actual Law satisfaction. -/
theorem endpointMixed_source (domain value : Bool) (observe : Bool → Bool) :
    leftEndpoint endpointTheory endpointTheory (𝟙 endpointTheory)
      (endpointMixed domain value observe).model = source.model :=
  assembleEndpointModel_left (𝟙 endpointTheory) NameOnlyBasicExamples.fixedData source
    (target domain value observe) (rawH domain value observe)

/-- Original target-model readback preserves the independent target choice. -/
theorem endpointMixed_target (domain value : Bool) (observe : Bool → Bool) :
    rightEndpoint endpointTheory endpointTheory (𝟙 endpointTheory)
      (endpointMixed domain value observe).model = (target domain value observe).model :=
  assembleEndpointModel_right (𝟙 endpointTheory) NameOnlyBasicExamples.fixedData source
    (target domain value observe) (rawH domain value observe)

end SHIGURE.SemanticChanges.LiteralMixedPartialExamples
