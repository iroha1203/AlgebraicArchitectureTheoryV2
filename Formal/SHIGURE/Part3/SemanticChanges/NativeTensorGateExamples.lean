import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTransport
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorContextExample
import Mathlib.Data.ZMod.Basic

/-! # Actual tensor maps with a fixed carrier and whole specified domains

The integral example has two variable sorts, a fixed scalar sort, and a
nullary primitive. The specified-domain example uses entire unary input
modules. Both examples enter the original native Law-model categories.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeGateExamples

open CategoryTheory TensorRealization

/-- Construction 7.5 tensor fixture. The two Boolean labels distinguish variable sorts while the
extra option labels the shared scalar constant's sort. -/
abbrev SortName := Option Bool

/-- A nonempty total vocabulary has a constant at the shared fixed sort. -/
noncomputable def signature : Signature where
  SortType := SortName
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[], none⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- The integral tensor presentation retains its displayed primitive and has no extra Laws. -/
noncomputable def theory : Presentation ℤ where
  signature := signature
  fullDomain := ⟨inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩
  LawName := Empty
  law := Empty.elim

/-- Each original carrier is the coefficient line and the fixed constant is zero. -/
noncomputable def model (R : CommAlgCat.{0} ℤ) : Models theory R where
  obj := {
    carrier := fun _ => ModuleCat.of R R
    total _ := 0
    quantity q := nomatch q }
  property l := nomatch l

/-- The independently chosen state scalars fix the shared carrier. -/
noncomputable def carrierMaps (R : CommAlgCat.{0} ℤ) (a b : R) :
    ∀ s : SortName, (model R).obj.carrier s →ₗ[R] (model R).obj.carrier s
  | none => LinearMap.id
  | some false => a • LinearMap.id
  | some true => b • LinearMap.id

/-- The original raw maps preserve the nullary primitive at its fixed output sort. -/
theorem carrierMaps_preserve (R : CommAlgCat.{0} ℤ) (a b : R) :
    PrimitiveLinearPreserves (model R).obj (model R).obj (carrierMaps R a b) where
  total _ _ := rfl
  quantity q := nomatch q

/-- Native arrows are constructed from the original state scalars and their primitive equations. -/
noncomputable def nativeMap (R : CommAlgCat.{0} ℤ) (a b : R) : model R ⟶ model R :=
  ObjectProperty.homMk (carrierMaps_preserve R a b).toHom

/-- The fixed primitive language retains the shared sort and the actual constant. -/
noncomputable def fixedSignature : Signature where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[], ()⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- The fixed declaration inclusion keeps its sort and nullary total primitive. -/
noncomputable def fixedNames : Subsignature fixedSignature signature := ⟨{
  onSort _ := none
  onTotal := id
  onRel := Empty.elim
  onPartial := Empty.elim
  onQuantity := Empty.elim
  totalArity _ := rfl
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q }, by
    refine ⟨?_, Function.injective_id, ?_, ?_, ?_⟩
    · intro a b _; cases a; cases b; rfl
    · intro a; exact nomatch a
    · intro a; exact nomatch a
    · intro a; exact nomatch a⟩

/-- The shared data are the entire original native reduct, including its constant. -/
noncomputable def fixedObject (R : CommAlgCat.{0} ℤ) : FixedModels (P := theory) fixedNames R
    ((fixedReduct (P := theory) fixedNames R).obj (model R)) := ⟨model R, rfl⟩

/-- The independently constructed maps induce the identity on the actual whole shared reduct. -/
theorem nativeMap_fixes (R : CommAlgCat.{0} ℤ) (a b : R) :
    NativeFixedReduct.Fixes (fixedReduct (P := theory) fixedNames R) (fixedObject R) (fixedObject R)
      (nativeMap R a b) := by
  change (fixedReduct (P := theory) fixedNames R).map (nativeMap R a b) ≫ 𝟙 _ = 𝟙 _
  rw [Category.comp_id]
  apply TensorStructure.Hom.ext
  funext s
  cases s
  rfl

/-- The raw fixed-data equation constructs a morphism of the existing native fiber category. -/
noncomputable def fixedMap (R : CommAlgCat.{0} ℤ) (a b : R) : fixedObject R ⟶ fixedObject R :=
  (NativeFixedReduct.homEquiv (fixedReduct (P := theory) fixedNames R) (fixedObject R) (fixedObject R)).symm
    ⟨nativeMap R a b, nativeMap_fixes R a b⟩

/-- A variable carrier can collapse while the entire fixed primitive reduct is retained. -/
theorem fixedMap_zero_values (x : ℤ) :
    (fixedMap (CommAlgCat.of ℤ ℤ) 0 3).val.hom.onSort (some false) x = 0 ∧
      (fixedMap (CommAlgCat.of ℤ ℤ) 0 3).val.hom.onSort none x = x := by
  constructor
  · change (0 : ℤ) • x = 0
    exact zero_smul _ _
  · rfl

/-- The same permitted fixed-data arrow is noninjective on the original variable carrier. -/
theorem fixedMap_not_injective :
    ¬ Function.Injective ((fixedMap (CommAlgCat.of ℤ ℤ) 0 3).val.hom.onSort (some false)) := by
  intro h
  have e : (0 : ℤ) = (1 : ℤ) :=
    h ((fixedMap_zero_values (0 : ℤ)).1.trans (fixedMap_zero_values (1 : ℤ)).1.symm)
  exact Int.zero_ne_one e

/-- Scaling the fixed carrier still preserves the zero primitive in the ambient model category. -/
noncomputable def wrongFixedMap : model (CommAlgCat.of ℤ ℤ) ⟶ model (CommAlgCat.of ℤ ℤ) :=
  ObjectProperty.homMk {
    onSort _ := (2 : ℤ) • LinearMap.id
    preservesTotal _ _ := by change (2 : ℤ) • (0 : ℤ) = (0 : ℤ); exact smul_zero _
    preservesQuantity q := nomatch q }

/-- The ambient preserving arrow is excluded because it changes the actual shared carrier. -/
theorem wrongFixedMap_rejected :
    ¬ NativeFixedReduct.Fixes (fixedReduct (P := theory) fixedNames (CommAlgCat.of ℤ ℤ))
      (fixedObject (CommAlgCat.of ℤ ℤ)) (fixedObject (CommAlgCat.of ℤ ℤ)) wrongFixedMap := by
  intro h
  change (fixedReduct (P := theory) fixedNames (CommAlgCat.of ℤ ℤ)).map wrongFixedMap ≫ 𝟙 _ = 𝟙 _ at h
  rw [Category.comp_id] at h
  have e := congrArg (fun f => f.onSort () (1 : ℤ)) h
  change (2 : ℤ) * 1 = 1 at e
  norm_num at e

/-- A genuine coefficient algebra map reduces integral coefficients modulo two. -/
noncomputable def modTwo : CommAlgCat.of ℤ ℤ ⟶ CommAlgCat.of ℤ (ZMod 2) :=
  CommAlgCat.ofHom (Algebra.ofId ℤ (ZMod 2))

/-- The native coefficient functor transports the same full original model arrow. -/
noncomputable def transportedMap := (coefficientChange theory modTwo).map
  (nativeMap (CommAlgCat.of ℤ ℤ) 2 3)

/-- The transported carrier map is the actual scalar extension of the original linear map. -/
theorem transportedMap_onSort (s : SortName) :
    letI := modTwo.hom.toRingHom.toAlgebra
    transportedMap.hom.onSort s =
      (extendStructureMap (CommAlgCat.of ℤ (ZMod 2))
        (nativeMap (CommAlgCat.of ℤ ℤ) 2 3).hom).onSort s := rfl

namespace Domains

open Specified
open scoped TensorProduct

/-- The specified language has both a unary relation and a unary partial operation. -/
noncomputable def theory : Specified.Presentation ℚ where
  totalTheory := Specified.UnaryContextExample.totalTheory
  Rel := Unit
  Partial := Unit
  relInputs _ := [()]
  partialArity _ := ⟨[()], ()⟩

/-- Unary input tensors retain all linear combinations in the original rational input module. -/
abbrev Input := InputTensor ℚ (fun _ : Unit => ModuleCat.of ℚ ℚ) [()]

/-- An actual native model chooses either the whole or zero relation and partial domain. -/
noncomputable def model (large : Bool) : Specified.Models theory Specified.UnaryContextExample.scalars where
  obj := {
    toTensorStructure := {
      carrier := fun _ => ModuleCat.of ℚ ℚ
      total f := nomatch f
      quantity q := nomatch q }
    rel _ := if large then ⊤ else ⊥
    dom _ := if large then ⊤ else ⊥
    partialValue _ := 0 }
  property := ⟨by
    intro p
    cases large with
    | false =>
      change UniversallyInjective (⊥ : Submodule ℚ Input).subtype
      refine universallyInjective_of_retraction _ 0 ?_
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact (show x.val = 0 from x.property).symm
    | true =>
      change UniversallyInjective (⊤ : Submodule ℚ Input).subtype
      exact universallyInjective_of_retraction _ Submodule.topEquiv.symm.toLinearMap
        (LinearMap.ext fun x => Submodule.topEquiv.symm_apply_apply x),
    fun l => nomatch l⟩

/-- The original identity linear carrier family in the ambient tensor structures. -/
noncomputable def identityCarrier : (model true).obj.toTensorStructure ⟶ (model false).obj.toTensorStructure where
  onSort _ := LinearMap.id
  preservesTotal f := nomatch f
  preservesQuantity q := nomatch q

/-- The identity on carriers acts as the identity on the entire unary input module. -/
theorem identity_input (x : Input) :
    TensorDomainStructure.inputMap identityCarrier [()] x = x := by
  change PiTensorProduct.map (fun _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) x = x
  rw [PiTensorProduct.map_id]
  rfl

/-- Endpoint Laws and total equations do not permit a map that loses the original partial domain. -/
theorem domain_identity_rejected :
    ¬ ∃ h : model true ⟶ model false, (h.hom.val ()).hom = (LinearMap.id : ℚ →ₗ[ℚ] ℚ) := by
  rintro ⟨h, hh⟩
  let x : (model true).obj.dom () :=
    ⟨PiTensorProduct.tprod ℚ (fun _ => (1 : ℚ)), Submodule.mem_top⟩
  have hd := (TensorDomainStructure.readLinearArrow h.hom).domain () x
  have e : TensorDomainStructure.forgetHom h.hom = identityCarrier := by
    apply TensorStructure.Hom.ext
    funext s
    cases s
    exact hh
  change TensorDomainStructure.inputMap (TensorDomainStructure.forgetHom h.hom) [()] x.val ∈
    (⊥ : Submodule ℚ Input) at hd
  rw [e, identity_input] at hd
  have hv := congrArg (singleArgumentEquiv (fun _ : Unit => ModuleCat.of ℚ ℚ) ())
    (show x.val = 0 from hd)
  dsimp only [x] at hv
  have oneValue := singleArgumentEquiv_tprod
    (fun _ : Unit => ModuleCat.of ℚ ℚ) ()
    (fun _ : TensorPosition [(())] => (1 : ℚ))
  have zeroValue := map_zero (singleArgumentEquiv (fun _ : Unit => ModuleCat.of ℚ ℚ) ())
  exact one_ne_zero (oneValue.symm.trans (hv.trans zeroValue))

/-- The positive raw interpretation uses the same native model and its full original identity map. -/
noncomputable def positive : Specified.PrimitiveModelMap (Specified.Interpretation.id theory) (model true) (model true) :=
  Specified.PrimitiveModelMap.ofModelHom
    (eqToHom (Functor.congr_obj
      (Specified.theory_identity theory Specified.UnaryContextExample.scalars) (model true)).symm)

/-- Every relation, domain and partial-value component survives the positive whole-arrow round trip. -/
theorem positive_whole_recovery :
    Specified.PrimitiveModelMap.ofModelHom positive.toModelHom = positive :=
  Specified.PrimitiveModelMap.ofModelHom_toModelHom positive

end Domains
end SHIGURE.SemanticChanges.TensorTheory.NativeGateExamples
