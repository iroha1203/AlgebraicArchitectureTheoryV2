import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryPullback

/-! # Lifting arbitrary theories, models and maps to the empty fixed vocabulary -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.ClosedFixedTheoryEmptyExamples

open CategoryTheory

/-- The completely empty fixed vocabulary at the universe of an arbitrary theory. -/
def emptySignature : Signature.{u} where
  SortType := PEmpty
  Total := PEmpty
  totalArity := fun x => PEmpty.elim x
  Rel := PEmpty
  relInputs := fun x => PEmpty.elim x
  Partial := PEmpty
  partialArity := fun x => PEmpty.elim x
  Quantity := PEmpty
  quantityArity := fun x => PEmpty.elim x

/-- There is no data to choose for the complete empty fixed reduct. -/
def emptyData : Structure emptySignature.{u} where
  carrier := fun x => PEmpty.elim x
  total := fun x => PEmpty.elim x
  relation := fun x => PEmpty.elim x
  partialDomain := fun x => PEmpty.elim x
  partialValue := fun x => PEmpty.elim x
  quantity := fun x => PEmpty.elim x

/-- The actual empty vocabulary has a closed inclusion into every signature. -/
def emptyNames (S : Signature.{u}) : Subsignature emptySignature S :=
  ⟨{
    onSort := PEmpty.elim
    onTotal := PEmpty.elim
    onRel := PEmpty.elim
    onPartial := PEmpty.elim
    onQuantity := PEmpty.elim
    totalArity := fun x => PEmpty.elim x
    relInputs := fun x => PEmpty.elim x
    partialArity := fun x => PEmpty.elim x
    quantityArity := fun x => PEmpty.elim x }, by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro x <;> exact PEmpty.elim x⟩

/-- Every original theory is an object with the completely empty fixed vocabulary. -/
def withEmptyFixed (T : Theory.{u}) : ClosedFixedTheory emptySignature :=
  ⟨T, emptyNames T.signature⟩

/-- Empty source primitives generate syntactic equivalence of all interpretations. -/
private theorem empty_interpretations_equivalent {T : Theory.{u}}
    (f g : Interpretation emptySignature.emptyTheory T) : f.Equivalent g := by
  refine Interpretation.Equivalent.of_translation (by
    funext s
    exact PEmpty.elim s) ?_
  refine ⟨?_, ?_, ?_⟩
  · intro op
    cases op with
    | total x => exact PEmpty.elim x
    | partialOp x => exact PEmpty.elim x
    | quantity x => exact PEmpty.elim x
  · intro x
    exact PEmpty.elim x
  · intro x
    exact PEmpty.elim x

/-- Any two actual quotient arrows from the empty theory agree by quotient induction. -/
theorem empty_hom_unique {T : Theory.{u}} (f g : emptySignature.emptyTheory ⟶ T) :
    f = g :=
  Quotient.inductionOn₂ f g fun a b =>
    Quotient.sound (empty_interpretations_equivalent a b)

/-- Every original quotient arrow satisfies the empty under-category triangle. -/
theorem empty_triangle {S T : Theory.{u}} (f : S ⟶ T) :
    (emptyNames S.signature).val.ambientHom ≫ f =
      (emptyNames T.signature).val.ambientHom :=
  empty_hom_unique _ _

/-- No additional preservation input is required to lift any original theory arrow. -/
def liftTheoryHom {S T : Theory.{u}} (f : S ⟶ T) :
    ClosedFixedTheory.Hom (withEmptyFixed S) (withEmptyFixed T) :=
  ClosedFixedTheory.Hom.mk f (empty_triangle f)

/-- The lifted fixed-theory arrow retains exactly the given quotient arrow. -/
theorem liftTheoryHom_theoryHom {S T : Theory.{u}} (f : S ⟶ T) :
    (liftTheoryHom f).theoryHom = f := rfl

/-- Every original structure has the complete prescribed empty reduct. -/
theorem empty_reduct {S : Signature.{u}} (A : Structure S) :
    (emptyNames S).val.restrict A = emptyData := by
  refine Structure.ext ?_ ?_ ?_ ?_ ?_ ?_
  · funext s; exact PEmpty.elim s
  all_goals exact Function.hfunext (by rfl) (fun x _ _ => PEmpty.elim x)

/-- All actual ordinary models acquire the generated empty reduct. -/
def wrapModel {T : Theory.{u}} (A : Model T) : (withEmptyFixed T).fixedModels emptyData :=
  ⟨A, empty_reduct A.obj⟩

/-- All original model maps satisfy the empty fixed-carrier condition. -/
def wrapModelHom {T : Theory.{u}} {A B : Model T} (g : A ⟶ B) :
    FixedModel.Hom (wrapModel A) (wrapModel B) :=
  FixedModel.Hom.mk g (by intro s; exact PEmpty.elim s)

/-- Empty fixed data admits every ordinary model and every ordinary arrow functorially. -/
def wrap (T : Theory.{u}) : Model T ⥤ (withEmptyFixed T).fixedModels emptyData where
  obj := wrapModel
  map := wrapModelHom
  map_id _ := FixedModel.Hom.ext rfl
  map_comp _ _ := FixedModel.Hom.ext rfl

/-- Reading a wrapped arrow recovers the complete original map, with no restriction. -/
theorem wrapModelHom_modelHom {T : Theory.{u}} {A B : Model T} (g : A ⟶ B) :
    FixedModel.Hom.modelHom (wrapModelHom g) = g := rfl

/-- The generic fixed-model pullback retains every original object pullback. -/
theorem empty_pullback_model {S T : Theory.{u}} (f : S ⟶ T) (A : Model T) :
    ((ClosedFixedTheory.pullback emptyData (liftTheoryHom f)).obj (wrapModel A)).model =
      (Theory.modelPullback f).obj A := rfl

/-- The generic fixed-model pullback retains every original arrow pullback. -/
theorem empty_pullback_map {S T : Theory.{u}} (f : S ⟶ T) {A B : Model T} (g : A ⟶ B) :
    FixedModel.Hom.modelHom
      ((ClosedFixedTheory.pullback emptyData (liftTheoryHom f)).map (wrapModelHom g)) =
      (Theory.modelPullback f).map g := rfl

end SHIGURE.SemanticChanges.ClosedFixedTheoryEmptyExamples
