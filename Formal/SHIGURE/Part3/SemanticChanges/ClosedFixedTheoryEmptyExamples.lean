import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryEmptyVocabulary
import Formal.SHIGURE.Part1.NameOnlyFullExamples

/-! # Empty fixed vocabularies and actual empty carriers

## Implementation notes

The completely empty signature is universe polymorphic because the ambient
theory is arbitrary. Its quotient triangles are proved syntactically from
empty source families. All ordinary models and model maps are then admitted
by the existing fixed-model category. The separate one-sort example retains
an actual empty carrier under the same generic pullback.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.ClosedFixedTheoryEmptyExamples

open CategoryTheory

/-- An actual Bool structure with no primitives supports arbitrary carrier functions. -/
def boolStructure : Structure NameOnlyFullExamples.emptyCarrierSignature where
  carrier _ := Bool
  total := fun x => PEmpty.elim x
  relation := fun x => PEmpty.elim x
  partialDomain := fun x => PEmpty.elim x
  partialValue := fun x => PEmpty.elim x
  quantity := fun x => PEmpty.elim x

/-- The Bool carrier is an actual original model of the empty family of Laws. -/
def boolModel : Model NameOnlyFullExamples.emptyCarrierSignature.emptyTheory :=
  boolStructure.emptyModel

/-- A nonidentity ordinary map collapses both actual Boolean elements to false. -/
def boolConstant : boolModel ⟶ boolModel :=
  InducedCategory.homMk {
    onSort := fun _ _ => false
    total_comm := fun x => PEmpty.elim x
    relation_mem := fun x => PEmpty.elim x
    partial_mem := fun x => PEmpty.elim x
    partial_comm := fun x => PEmpty.elim x
    quantity_comm := fun x => PEmpty.elim x }

/-- The nonidentity carrier map is an allowed map with completely empty fixed data. -/
theorem wrapped_boolConstant_true :
    (FixedModel.Hom.modelHom (wrapModelHom boolConstant)).hom.onSort () true = false := rfl

/-- The admitted original model map really differs from the identity. -/
theorem boolConstant_ne_id : boolConstant ≠ 𝟙 boolModel := by
  intro h
  have value := congrArg (fun g : boolModel ⟶ boolModel => g.hom.onSort () true) h
  exact Bool.noConfusion value

/-- Identity theory pullback retains the actual nonidentity model map in full. -/
theorem boolConstant_pullback :
    HEq (FixedModel.Hom.modelHom
      ((ClosedFixedTheory.pullback emptyData
        (liftTheoryHom (𝟙 NameOnlyFullExamples.emptyCarrierSignature.emptyTheory))).map
          (wrapModelHom boolConstant))) boolConstant := by
  rw [empty_pullback_map]
  have map_heq
      (F G : Model NameOnlyFullExamples.emptyCarrierSignature.emptyTheory ⥤
        Model NameOnlyFullExamples.emptyCarrierSignature.emptyTheory) (h : F = G) :
      HEq (F.map boolConstant) (G.map boolConstant) := by
    cases h
    rfl
  exact map_heq _ _
    (Theory.modelPullback_id NameOnlyFullExamples.emptyCarrierSignature.emptyTheory)

/-- Keep the single sort and its empty family of primitives as a closed vocabulary. -/
def emptyCarrierNames : Subsignature NameOnlyFullExamples.emptyCarrierSignature
    NameOnlyFullExamples.emptyCarrierSignature :=
  ⟨SignatureNames.identity _, ⟨Function.injective_id, Function.injective_id,
    Function.injective_id, Function.injective_id, Function.injective_id⟩⟩

/-- The single-sort theory with its whole vocabulary fixed. -/
def emptyCarrierTheory : ClosedFixedTheory NameOnlyFullExamples.emptyCarrierSignature :=
  ⟨NameOnlyFullExamples.emptyCarrierSignature.emptyTheory, emptyCarrierNames⟩

/-- The independently given empty-carrier model has exactly the prescribed reduct. -/
def emptyCarrierModel : emptyCarrierTheory.fixedModels
    NameOnlyFullExamples.emptyCarrierStructure :=
  ⟨NameOnlyFullExamples.emptyCarrierModel,
    SignatureNames.restrict_identity NameOnlyFullExamples.emptyCarrierStructure⟩

/-- The same generic pullback acts on an actual model with an empty carrier. -/
def pulledEmptyCarrier : emptyCarrierTheory.fixedModels
    NameOnlyFullExamples.emptyCarrierStructure :=
  (ClosedFixedTheory.pullback NameOnlyFullExamples.emptyCarrierStructure
    (𝟙 emptyCarrierTheory)).obj emptyCarrierModel

/-- The full actual pulled-back structure retains the independently given empty carrier. -/
theorem pulledEmptyCarrier_obj : pulledEmptyCarrier.model.obj =
    NameOnlyFullExamples.emptyCarrierStructure := by
  change ((Theory.modelPullback (𝟙 emptyCarrierTheory.theory)).obj
    NameOnlyFullExamples.emptyCarrierModel).obj = _
  rw [Theory.modelPullback_id]
  rfl

/-- The generic construction generates the complete fixed reduct in the empty-carrier case. -/
theorem pulledEmptyCarrier_fixed :
    emptyCarrierNames.val.restrict pulledEmptyCarrier.model.obj =
      NameOnlyFullExamples.emptyCarrierStructure :=
  ClosedFixedTheory.pullback_obj_reduct NameOnlyFullExamples.emptyCarrierStructure
    (𝟙 emptyCarrierTheory) emptyCarrierModel

/-- Generic pullback retains the original identity map on the actual empty carrier model. -/
theorem pulledEmptyCarrier_map :
    FixedModel.Hom.modelHom
      ((ClosedFixedTheory.pullback NameOnlyFullExamples.emptyCarrierStructure
        (𝟙 emptyCarrierTheory)).map (𝟙 emptyCarrierModel)) =
      (Theory.modelPullback (𝟙 emptyCarrierTheory.theory)).map
        (𝟙 NameOnlyFullExamples.emptyCarrierModel) := rfl

end SHIGURE.SemanticChanges.ClosedFixedTheoryEmptyExamples
