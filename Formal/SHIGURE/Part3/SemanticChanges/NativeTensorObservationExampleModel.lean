import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorFixedObservationModels

/-! # An actual tensor change that forgets part of a state and keeps its value -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample

open CategoryTheory TensorRealization

/-- Sort `true` is the state. Sort `false` is the designated value. Both
observation names have the same unary type. -/
abbrev signature : Signature where
  SortType := Bool
  Total := Bool
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[true], false⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- The state carrier may discard its second coordinate without changing the value. -/
def carriers : signature.SortType → ModuleCat ℚ
  | true => ModuleCat.of ℚ (ℚ × ℚ)
  | false => ModuleCat.of ℚ ℚ

/-- The only input position of either designated observation. -/
def point : TensorPosition [true] := ⟨true, Var.here⟩

/-- The unary arity reduces the multilinearity checks for the coordinate observation in Setup 7.1 to
one input position. -/
private theorem input_eq (i : TensorPosition ([true] : List Bool)) : i = point := by
  obtain ⟨_, v⟩ := i
  cases v with
  | here => rfl
  | there v => exact nomatch v

/-- The original read evaluates the first coordinate. The second name is
the zero linear read on the same state and value carriers. -/
def operation (o : Bool) : TensorOperation ℚ carriers ⟨[true], false⟩ := by
  cases o with
  | false => exact 0
  | true =>
    exact {
      toFun := fun x => (x point).1
      map_update_add' := by
        intro _ x i a b
        have hi := input_eq i
        subst i
        simp only [Function.update_self]; rfl
      map_update_smul' := by
        intro _ x i a b
        have hi := input_eq i
        subst i
        simp only [Function.update_self]; rfl }

/-- An actual ordinary tensor theory containing both designated read names. -/
def theory : Presentation ℚ where
  signature := signature
  fullDomain := ⟨inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩
  LawName := Empty
  law := Empty.elim

/-- The whole actual native model used on both ends of the change. -/
def model : Models theory ℚ where
  obj := ⟨carriers, operation, fun q => nomatch q⟩
  property l := nomatch l

/-- Read each original sort: drop the state auxiliary coordinate and keep the value. -/
def maps : ∀ s, carriers s →ₗ[ℚ] carriers s
  | true => (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)
  | false => LinearMap.id

/-- Both operations are preserved by the same actual noninjective state change. -/
def native : model ⟶ model :=
  ObjectProperty.homMk {
    onSort := fun s => maps s
    preservesTotal := fun o x => by cases o <;> rfl
    preservesQuantity := fun q => nomatch q }

/-- The original native state change is noninjective even though its value map is the identity. -/
theorem native_not_injective : ¬ Function.Injective (native.hom.onSort true) := by
  intro inj
  have e := @inj ((0, 0) : ℚ × ℚ) (0, 1) rfl
  exact zero_ne_one (congrArg Prod.snd e)

/-- The shared vocabulary fixes the original observation value sort. -/
abbrev valueSignature : Signature where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity := Empty.elim
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- Select the same old value sort without declaring the state as shared data. -/
def valueNames : Subsignature valueSignature signature :=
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

/-- Retain the value of the actual tensor model as the common fixed data. -/
def valueData := (fixedReduct (P := theory) valueNames (CommAlgCat.of ℚ ℚ)).obj model

/-- The model with the same named fixed value at both ends. -/
def fixedModel : FixedModels (P := theory) valueNames (CommAlgCat.of ℚ ℚ) valueData :=
  ⟨model, rfl⟩

/-- The same native change fixes the full original value reduct. -/
def fixedMap : fixedModel ⟶ fixedModel :=
  (NativeFixedReduct.homEquiv (fixedReduct (P := theory) valueNames (CommAlgCat.of ℚ ℚ))
    fixedModel fixedModel).symm ⟨native, by
      change (fixedReduct (P := theory) valueNames (CommAlgCat.of ℚ ℚ)).map native ≫
        eqToHom fixedModel.property = eqToHom fixedModel.property
      have mapped : (fixedReduct (P := theory) valueNames (CommAlgCat.of ℚ ℚ)).map native = 𝟙 valueData := by
        apply TensorStructure.Hom.ext
        funext s
        rw [fixedReduct_map_onSort]
        cases s
        rfl
      rw [mapped]
      exact Category.id_comp _⟩

end SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample
