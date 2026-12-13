import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorObservationExampleModel

/-! # The designated observation used with an original specified partial operation -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.TensorObservationExample

open CategoryTheory TensorRealization NativeTensorObservation

open SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample (carriers maps)

/-- Test the observation equation of Construction 7.5 over the rational identity algebra with a full
partial domain. -/
private abbrev scalars := CommAlgCat.of ℚ ℚ

/-- Use the same native coordinate observation together with a named partial operation. -/
def theory : Presentation ℚ where
  totalTheory := TensorTheory.TensorObservationExample.theory
  Rel := Empty
  Partial := Unit
  relInputs := Empty.elim
  partialArity _ := ⟨[true], false⟩

/-- The partial declaration keeps its actual whole input tensor domain. -/
def model : Models theory scalars where
  obj := {
    toTensorStructure := ⟨carriers, TensorTheory.TensorObservationExample.operation, fun q => nomatch q⟩
    rel := fun r => nomatch r
    dom := fun _ => ⊤
    partialValue := fun _ => 0 }
  property := ⟨fun _ => universallyInjective_of_retraction _ Submodule.topEquiv.symm.toLinearMap
    (LinearMap.ext fun x => Submodule.topEquiv.symm_apply_apply x), fun l => nomatch l⟩

/-- The same original collapse is a native map of the entire specified-domain diagram. -/
def native : model ⟶ model :=
  ObjectProperty.homMk (TensorDomainStructure.homOfLinearMaps
    { onSort := maps
      preservesTotal := fun o x => by cases o <;> rfl
      preservesQuantity := fun q => nomatch q }
    (fun r => nomatch r) (fun _ _ => by simp [model])
    (fun _ _ => by
      change maps false 0 = 0
      exact map_zero _))

/-- Neither the observation nor the presence of the domain forces native state maps to be injective. -/
theorem native_not_injective : ¬ Function.Injective ((native.hom.val true).hom) := by
  intro inj
  have e := @inj ((0, 0) : ℚ × ℚ) (0, 1) rfl
  exact zero_ne_one (congrArg Prod.snd e)

/-- Name the same existing value carrier in the diagram with an original domain. -/
def valueNames : Subsignature TensorTheory.TensorObservationExample.valueSignature theory.signature :=
  ⟨{
    onSort := fun _ => false
    onTotal := Empty.elim, onRel := Empty.elim, onPartial := Empty.elim, onQuantity := Empty.elim
    totalArity t := nomatch t
    relInputs r := nomatch r
    partialArity p := nomatch p
    quantityArity q := nomatch q }, by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x y _
        exact Subsingleton.elim x y
      · intro t; exact nomatch t
      · intro r; exact nomatch r
      · intro p; exact nomatch p
      · intro q; exact nomatch q⟩

/-- Use the actual native value reduct in the specified fixed fiber. -/
def valueData := (fixedReduct (P := theory) valueNames scalars).obj model

/-- The original specified fixed model still has its partial operation. -/
def fixedModel : FixedModels (P := theory) valueNames scalars valueData :=
  ⟨model, rfl⟩

/-- The native noninjective map fixes the original designated value module. -/
def fixedMap : fixedModel ⟶ fixedModel :=
  (NativeFixedReduct.homEquiv (fixedReduct (P := theory) valueNames scalars)
    fixedModel fixedModel).symm ⟨native, by
      change (fixedReduct (P := theory) valueNames scalars).map native ≫
        eqToHom fixedModel.property = eqToHom fixedModel.property
      have mapped : (fixedReduct (P := theory) valueNames scalars).map native = 𝟙 valueData := by
        apply TensorDomainStructure.hom_ext
        intro s
        cases s
        rfl
      rw [mapped]
      exact Category.id_comp _⟩

/-- The original fixed state map with its nontrivial ambient domain satisfies
the designated unary observation equality at every native state. -/
theorem designated_partial_model_read
    (x : ∀ i : TensorPosition [true], fixedModel.val.obj.carrier i.1) :
    fixedObservationRead valueNames scalars fixedModel true (r := ()) rfl
      (fun p => (fixedMap.val.hom.val p.1).hom (x p)) =
    fixedObservationRead valueNames scalars fixedModel true (r := ()) rfl x :=
  fixedObservationRead_map valueNames scalars fixedMap true (r := ()) rfl x

end SHIGURE.SemanticChanges.TensorTheory.Specified.TensorObservationExample
