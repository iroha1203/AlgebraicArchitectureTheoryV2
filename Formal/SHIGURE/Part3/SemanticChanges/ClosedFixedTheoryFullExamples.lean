import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryPullback
import Formal.SHIGURE.Part1.NameOnlyFullExamples

/-! # Closed fixed pullback with every primitive family

The original Bool fixture has independent meanings for its two names in each
family. The fixed vocabulary selects false; the permitted ambient arrow sends
both names to false. Its actual model pullback therefore changes the other
names while preserving the complete prescribed reduct, including the proper
partial domain and its dependent value.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.ClosedFixedTheoryFullExamples

open CategoryTheory

/-- The complete unary vocabulary embeds into the independent ambient fixture. -/
def fixedNames : Subsignature NameOnlyFullExamples.fixedSignature
    NameOnlyFullExamples.ambientSignature :=
  ⟨NameOnlyFullExamples.names, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro a b _ <;> cases a <;> cases b <;> rfl⟩

/-- The ambient theory retains every family of the closed fixed vocabulary. -/
def fixedTheory : ClosedFixedTheory NameOnlyFullExamples.fixedSignature :=
  ⟨NameOnlyFullExamples.ambientSignature.emptyTheory, fixedNames⟩

/-- The independently prescribed original model has the entire required reduct. -/
def originalModel : fixedTheory.fixedModels NameOnlyFullExamples.fixedData :=
  ⟨NameOnlyFullExamples.ambientModel, by
    change NameOnlyFullExamples.names.restrict NameOnlyFullExamples.ambientModel.obj =
      NameOnlyFullExamples.fixedData
    calc
      _ = NameOnlyFullExamples.actualPullback.obj :=
        (SignatureNames.toInterpretation_pullback_obj_restrict
          (T := NameOnlyFullExamples.ambientSignature.emptyTheory)
          NameOnlyFullExamples.names NameOnlyFullExamples.ambientModel).symm
      _ = _ := NameOnlyFullExamples.actualPullback_obj_eq⟩

/-- Collapse the independently mutable name in every family onto its fixed name. -/
def collapseNames : SignatureNames NameOnlyFullExamples.ambientSignature
    NameOnlyFullExamples.ambientSignature where
  onSort := id
  onTotal _ := false
  onRel _ := false
  onPartial _ := false
  onQuantity _ := false
  totalArity _ := rfl
  relInputs _ := rfl
  partialArity _ := rfl
  quantityArity _ := rfl

/-- The composite really retains all five fixed name functions and their arities. -/
private theorem collapse_names_comp : collapseNames.comp NameOnlyFullExamples.names =
    NameOnlyFullExamples.names := by
  rfl

/-- The actual quotient triangle follows from composition of the original names. -/
theorem collapse_triangle : fixedNames.val.ambientHom ≫ collapseNames.theoryHom =
    fixedNames.val.ambientHom := by
  change NameOnlyFullExamples.names.theoryHom ≫ collapseNames.theoryHom =
    NameOnlyFullExamples.names.theoryHom
  rw [← SignatureNames.theoryHom_comp, collapse_names_comp]

/-- This allowed quotient morphism changes the ambient names outside the fixed part. -/
def collapse : ClosedFixedTheory.Hom fixedTheory fixedTheory :=
  ClosedFixedTheory.Hom.mk collapseNames.theoryHom collapse_triangle

/-- Independent expected data after collapse, with both partial domains proper. -/
def collapsedStructure : Structure NameOnlyFullExamples.ambientSignature where
  carrier _ := Bool
  total _ xs := xs.head
  relation _ := {xs | xs.head = false}
  partialDomain _ := {xs | xs.head = false}
  partialValue _ _ := false
  quantity _ xs := !xs.head

/-- The original model is pulled back by the generic fixed-model functor. -/
def collapsedModel : fixedTheory.fixedModels NameOnlyFullExamples.fixedData :=
  (ClosedFixedTheory.pullback NameOnlyFullExamples.fixedData collapse).obj originalModel

/-- Every actual model field agrees with independently written expected data. -/
theorem collapsedModel_obj : collapsedModel.model.obj = collapsedStructure := by
  change ((Theory.modelPullback collapseNames.theoryHom).obj
    NameOnlyFullExamples.ambientModel).obj = _
  erw [SignatureNames.ambientHom_pullback_obj_restrict]
  exact Structure.ext rfl (heq_of_eq rfl) (heq_of_eq rfl)
    (heq_of_eq rfl) (heq_of_eq rfl) (heq_of_eq rfl)

/-- The quotient triangle generates the whole reduct without an extra certificate. -/
theorem collapsedModel_fixed : fixedNames.val.restrict collapsedModel.model.obj =
    NameOnlyFullExamples.fixedData :=
  ClosedFixedTheory.pullback_obj_reduct NameOnlyFullExamples.fixedData collapse originalModel

/-- Both pulled-back unary total names retain their input. -/
theorem collapsedModel_total (name b : Bool) :
    collapsedModel.model.obj.total name (NameOnlyFullExamples.tuple b) = b := by
  have h : HEq collapsedModel.model.obj.total collapsedStructure.total := by
    rw [collapsedModel_obj]
  rw [eq_of_heq h]
  rfl

/-- Each actual pulled-back relation contains false and excludes true. -/
theorem collapsedModel_relation (name : Bool) :
    NameOnlyFullExamples.tuple false ∈ collapsedModel.model.obj.relation name ∧
      NameOnlyFullExamples.tuple true ∉ collapsedModel.model.obj.relation name := by
  have h : HEq collapsedModel.model.obj.relation collapsedStructure.relation := by
    rw [collapsedModel_obj]
  rw [eq_of_heq h]
  exact ⟨rfl, fun h => Bool.noConfusion h⟩

/-- The nontrivial actual partial domains contain false and exclude true. -/
theorem collapsedModel_partialDomain (name : Bool) :
    NameOnlyFullExamples.tuple false ∈ collapsedModel.model.obj.partialDomain name ∧
      NameOnlyFullExamples.tuple true ∉ collapsedModel.model.obj.partialDomain name := by
  have h : HEq collapsedModel.model.obj.partialDomain collapsedStructure.partialDomain := by
    rw [collapsedModel_obj]
  rw [eq_of_heq h]
  exact ⟨rfl, fun h => Bool.noConfusion h⟩

/-- Dependent partial values are false on every actual pulled-back domain witness. -/
theorem collapsedModel_partialValue (name : Bool)
    (xs : collapsedModel.model.obj.partialDomain name) :
    collapsedModel.model.obj.partialValue name xs = false := by
  have h : ∀ (p : NameOnlyFullExamples.ambientSignature.Partial)
      (ys : collapsedModel.model.obj.partialDomain p),
      HEq (collapsedModel.model.obj.partialValue p ys) false := by
    rw [collapsedModel_obj]
    intro p ys
    rfl
  exact eq_of_heq (h name xs)

/-- Both actual quantity names negate either input after pullback. -/
theorem collapsedModel_quantity (name b : Bool) :
    collapsedModel.model.obj.quantity name (NameOnlyFullExamples.tuple b) = !b := by
  have h : HEq collapsedModel.model.obj.quantity collapsedStructure.quantity := by
    rw [collapsedModel_obj]
  rw [eq_of_heq h]
  rfl

/-- The original true relation contains true, exhibiting an actual ambient change. -/
theorem originalModel_relation_true : NameOnlyFullExamples.tuple true ∈
    originalModel.model.obj.relation true := rfl

/-- The independently true total name changes its value at false under pullback. -/
theorem originalModel_total_true : originalModel.model.obj.total true
    (NameOnlyFullExamples.tuple false) = true := rfl

end SHIGURE.SemanticChanges.ClosedFixedTheoryFullExamples
