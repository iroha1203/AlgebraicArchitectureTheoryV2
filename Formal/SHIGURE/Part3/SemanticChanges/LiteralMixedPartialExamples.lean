import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStructure
import Formal.SHIGURE.Part1.NameOnlyBasicExamples
import Formal.SHIGURE.Part1.WrittenCoefficientEquation
import Formal.SHIGURE.Part1.ObservedModels

/-! # Independent partial-quantity and observation endpoints

The state carrier changes from Bool × Bool to Bool by a noninjective
projection. The fixed value carrier and zero remain prescribed. Domains,
partial values and observations can be changed independently at the target.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedPartialExamples

open CategoryTheory LiteralMixed

/-- Three ordinary names: the shared zero, a state action, and an observation. -/
inductive TotalName
  | zero | action | observe

/-- False is the fixed value sort; true is the variable state sort. -/
def endpointSignature : Signature where
  SortType := Bool
  Total := TotalName
  totalArity
    | .zero => ⟨[], false⟩
    | .action => ⟨[true, false], true⟩
    | .observe => ⟨[true], false⟩
  Rel := Unit
  relInputs _ := [true, false]
  Partial := Unit
  partialArity _ := ⟨[true, false], false⟩
  Quantity := Unit
  quantityArity _ := ⟨[true, false], false⟩

/-- The closed fixed vocabulary contains the value sort and the entire nullary zero. -/
def fixedNames : Subsignature NameOnlyBasicExamples.fixedSignature endpointSignature :=
  ⟨{ onSort := fun _ => false
     onTotal := fun _ => .zero
     onRel := PEmpty.elim
     onPartial := PEmpty.elim
     onQuantity := PEmpty.elim
     totalArity _ := rfl
     relInputs := fun x => PEmpty.elim x
     partialArity := fun x => PEmpty.elim x
     quantityArity := fun x => PEmpty.elim x }, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b _; cases a; cases b; rfl
    · intro a b _; cases a; cases b; rfl
    · intro a; exact PEmpty.elim a
    · intro a; exact PEmpty.elim a
    · intro a; exact PEmpty.elim a⟩

/-- The actual endpoint theory imposes no further Laws on the independent primitives. -/
def endpointTheory : ClosedFixedTheory NameOnlyBasicExamples.fixedSignature :=
  ⟨endpointSignature.emptyTheory, fixedNames⟩

/-- The source state has an extra coordinate, independent of its fixed value carrier. -/
def sourceCarrier : Bool → Type
  | false => Bool
  | true => Bool × Bool

/-- A proper partial domain and a nonconstant observation on the original source. -/
def sourceStructure : Structure endpointSignature where
  carrier := sourceCarrier
  total
    | .zero, _ => false
    | .action, xs => xs.head
    | .observe, xs => xs.head.1
  relation _ := {xs | xs.head.1 = false}
  partialDomain _ := {xs | xs.head.1 = false}
  partialValue _ _ := false
  quantity _ xs := xs.tail.head

/-- Independent target data: domain, partial value and observation are separate inputs. -/
def targetStructure (domain value : Bool) (observe : Bool → Bool) : Structure endpointSignature where
  carrier _ := Bool
  total
    | .zero, _ => false
    | .action, xs => xs.head
    | .observe, xs => observe xs.head
  relation _ := Set.univ
  partialDomain _ := { _xs | domain = true }
  partialValue _ _ := value
  quantity _ xs := xs.tail.head

/-- The entire original source fixed reduct equals the prescribed zero structure. -/
theorem source_fixed : fixedNames.val.restrict sourceStructure = NameOnlyBasicExamples.fixedData := by
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext k xs; cases k; rfl
  · funext k; exact PEmpty.elim k
  · funext k; exact PEmpty.elim k
  · exact Function.hfunext (by rfl) (fun k _ _ => PEmpty.elim k)
  · funext k; exact PEmpty.elim k

/-- Every independent target choice retains the same whole fixed structure. -/
theorem target_fixed (domain value : Bool) (observe : Bool → Bool) :
    fixedNames.val.restrict (targetStructure domain value observe) =
      NameOnlyBasicExamples.fixedData := by
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext k xs; cases k; rfl
  · funext k; exact PEmpty.elim k
  · funext k; exact PEmpty.elim k
  · exact Function.hfunext (by rfl) (fun k _ _ => PEmpty.elim k)
  · funext k; exact PEmpty.elim k

/-- The independent original source as an actual fixed model. -/
def source : endpointTheory.fixedModels NameOnlyBasicExamples.fixedData :=
  ⟨sourceStructure.emptyModel, source_fixed⟩

/-- Every independent target, including the three negative choices, is an actual fixed model. -/
def target (domain value : Bool) (observe : Bool → Bool) :
    endpointTheory.fixedModels NameOnlyBasicExamples.fixedData :=
  ⟨(targetStructure domain value observe).emptyModel, target_fixed domain value observe⟩

/-- Identity on the prescribed values and first projection on the variable state. -/
def projection : (s : Bool) → sourceCarrier s → Bool
  | false => id
  | true => Prod.fst

/-- Raw added maps are specified independently of every preservation condition. -/
def rawH (domain value : Bool) (observe : Bool → Bool) :
    VariableMaps (𝟙 endpointTheory) NameOnlyBasicExamples.fixedData source
      (target domain value observe) :=
  fun s => projection s.val

/-- The actual mixed structure also exists for each of the independent negative choices. -/
def mixed (domain value : Bool) (observe : Bool → Bool) :=
  assembleStructure (𝟙 endpointTheory) NameOnlyBasicExamples.fixedData source
    (target domain value observe) (rawH domain value observe)

/-- The positive noninjective projection preserves all five original primitive families. -/
def preservingProjection : StructureMap sourceStructure (targetStructure true false id) where
  onSort := projection
  total_comm n xs := by cases n <;> rfl
  relation_mem _ _ _ := Set.mem_univ _
  partial_mem _ _ _ := rfl
  partial_comm _ _ := rfl
  quantity_comm _ _ := rfl

/-- Construction 7.5 example. Varying only the second Boolean gives a collision for the state
component of the mixed projection. -/
theorem projection_not_injective : ¬ Function.Injective (projection true) := by
  intro inj
  have bad := congrArg Prod.snd (inj (show projection true (false, false) =
    projection true (false, true) from rfl))
  exact Bool.noConfusion bad

/-- Domain preservation is forward: a target-defined input can be undefined at the source. -/
theorem domain_not_reflected :
    let xs : Assignment sourceCarrier [true, false] :=
      Assignment.cons (true, false) (Assignment.cons false Assignment.empty)
    xs.map projection ∈ (targetStructure true false id).partialDomain () ∧
      xs ∉ sourceStructure.partialDomain () := by
  exact ⟨rfl, Bool.noConfusion⟩

/-- An empty target domain prevents the same raw H from preserving partial definedness. -/
theorem empty_domain_rejects_projection :
    ¬ ∃ h : StructureMap sourceStructure (targetStructure false false id),
      h.onSort = projection := by
  rintro ⟨h, same⟩
  let xs : Assignment sourceCarrier [true, false] :=
    Assignment.cons (false, true) (Assignment.cons false Assignment.empty)
  have bad := h.partial_mem () xs (show xs ∈ sourceStructure.partialDomain () from rfl)
  exact Bool.noConfusion bad

/-- Changing only the partial value is detected even though the target domain remains full. -/
theorem changed_partial_value_rejects_projection :
    ¬ ∃ h : StructureMap sourceStructure (targetStructure true true id),
      h.onSort = projection := by
  rintro ⟨h, same⟩
  let xs : sourceStructure.partialDomain () :=
    ⟨Assignment.cons (false, true) (Assignment.cons false Assignment.empty), rfl⟩
  have bad := h.partial_comm () xs
  rw [same] at bad
  exact Bool.noConfusion bad

/-- Changing only the observation is detected at a state whose observed value is true. -/
theorem changed_observation_rejects_projection :
    ¬ ∃ h : StructureMap sourceStructure (targetStructure true false (fun _ => false)),
      h.onSort = projection := by
  rintro ⟨h, same⟩
  have bad := h.total_comm .observe
    (Assignment.cons (true, false) Assignment.empty)
  rw [same] at bad
  exact Bool.noConfusion bad

/-- This actual partial symbol is a partial quantity in the existing declaration type. -/
def partialQuantity : Quantities.QuantityDeclaration endpointSignature := .partialOp ()

/-- The existing observation metadata names the variable carrier and prescribed Bool values. -/
def observationShape : ObservationShape endpointSignature := ⟨Unit, fun _ => true, fun _ => Bool⟩

/-- The source's independently declared observation is its original total-operation readout. -/
def sourceObserved : ObservedModel endpointSignature.emptyTheory observationShape :=
  ⟨source.model, fun _ x => sourceStructure.total .observe (Assignment.cons x Assignment.empty)⟩

/-- The independent target observation uses the corresponding original total-operation slot. -/
def targetObserved (domain value : Bool) (observe : Bool → Bool) :
    ObservedModel endpointSignature.emptyTheory observationShape :=
  ⟨(target domain value observe).model,
    fun _ x => (targetStructure domain value observe).total .observe (Assignment.cons x Assignment.empty)⟩

/-- The independent positive data gives an arrow of the original observed-model category. -/
def observedProjection : sourceObserved ⟶ targetObserved true false id :=
  ObservedModel.Hom.mk (InducedCategory.homMk preservingProjection) (fun _ _ => rfl)

/-- The observed arrow retains exactly the original first projection at the state sort. -/
theorem observedProjection_apply (x : Bool × Bool) :
    (ObservedModel.Hom.modelHom observedProjection).hom.onSort true x = x.1 := rfl

/-- The original observation encoder records exactly the source projection. -/
theorem source_encoded_observation (x : Bool × Bool) :
    sourceObserved.extendStructure.total (.inr ()) (Assignment.cons x Assignment.empty) = x.1 := rfl

/-- The same existing encoder retains the independent target observation. -/
theorem target_encoded_observation (domain value : Bool) (observe : Bool → Bool) (x : Bool) :
    (targetObserved domain value observe).extendStructure.total (.inr ())
      (Assignment.cons x Assignment.empty) = observe x := rfl

/-- Changing the prescribed nullary zero gives an ordinary structure with a different fixed reduct. -/
def wrongZeroStructure : Structure endpointSignature :=
  { targetStructure true false id with
    total := fun n xs => match n with
      | .zero => true
      | .action => xs.head
      | .observe => xs.head }

/-- The fixed zero is semantic data, even though the sort carrier has not changed. -/
theorem wrong_zero_reduct :
    fixedNames.val.restrict wrongZeroStructure ≠ NameOnlyBasicExamples.fixedData := by
  intro same
  have value := congrArg (fun X : Structure NameOnlyBasicExamples.fixedSignature =>
    (⟨X.carrier, X.total () Assignment.empty⟩ : Σ C : Unit → Type, C ())) same
  have bad : (true : Bool) = false := eq_of_heq (Sigma.mk.inj value).2
  exact Bool.noConfusion bad

/-- No fixed-model packaging can turn that independently changed zero into the prescribed one. -/
theorem wrong_zero_not_fixed :
    ¬ ∃ A : endpointTheory.fixedModels NameOnlyBasicExamples.fixedData,
      A.model.obj = wrongZeroStructure := by
  rintro ⟨A, same⟩
  apply wrong_zero_reduct
  rw [← same]
  exact A.fixed

end SHIGURE.SemanticChanges.LiteralMixedPartialExamples
