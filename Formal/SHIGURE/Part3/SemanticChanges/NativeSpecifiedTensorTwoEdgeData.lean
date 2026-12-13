import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumersExamples

/-! # Two free sorts and a fixed primitive in the actual specified tensor models

## Implementation notes

The full relation and domain make the domain inclusion split by the identity.
The constant zero partial value is preserved by both original carrier maps.
This gives an integer model for the ambient chain with its two prescribed arrows.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate
open CategoryTheory NativeGateExamples TensorRealization

/-- The shared constant is unchanged and the free sorts support a genuine relation and partial map. -/
def theory : Specified.Presentation ℤ where
  totalTheory := NativeGateExamples.theory
  Rel := Unit
  Partial := Unit
  relInputs _ := [some true]
  partialArity _ := ⟨[some true], some true⟩

/-- Use the unary tensor on the free sort over a given integer algebra to split the full domain
inclusion in Setup 7.1. -/
private abbrev Input (R : CommAlgCat.{0} ℤ) :=
  InputTensor R (fun _ : SortName => ModuleCat.of R R) [some true]

/-- The whole unary relation and domain are the original input module, and the partial value is zero. -/
def model (R : CommAlgCat.{0} ℤ) : Specified.Models theory R where
  obj := {
    toTensorStructure := {
      carrier := fun _ => ModuleCat.of R R
      total _ := 0
      quantity q := nomatch q }
    rel _ := ⊤
    dom _ := ⊤
    partialValue _ := 0 }
  property := ⟨by
    intro p
    change UniversallyInjective (⊤ : Submodule R (Input R)).subtype
    exact universallyInjective_of_retraction _ Submodule.topEquiv.symm.toLinearMap
      (LinearMap.ext fun x => Submodule.topEquiv.symm_apply_apply x),
    fun l => nomatch l⟩

/-- The original independent scalings preserve the total constant. -/
private def tensorMap (R : CommAlgCat.{0} ℤ) (a b : R) :
    (model R).obj.toTensorStructure ⟶ (model R).obj.toTensorStructure where
  onSort := NativeGateExamples.carrierMaps R a b
  preservesTotal _ _ := rfl
  preservesQuantity q := nomatch q

/-- The native whole map preserves the relation, the domain, and the partial value. -/
def nativeMap (R : CommAlgCat.{0} ℤ) (a b : R) : model R ⟶ model R :=
  ObjectProperty.homMk (TensorDomainStructure.homOfLinearMaps (tensorMap R a b)
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)
    (fun _ _ => by
      change (tensorMap R a b).onSort (some true) 0 = 0
      exact map_zero _))

/-- The actual fixed vocabulary retains the same original carrier and nonempty total primitive. -/
def keptNames : Subsignature NativeGateExamples.fixedSignature theory.signature := ⟨{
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

/-- The fixed datum is the actual admissible reduct of the original specified model. -/
def sharedData (R : CommAlgCat.{0} ℤ) : AdmissibleDiagrams R NativeGateExamples.fixedSignature :=
  (admissibleFixedReduct (P := theory) keptNames R).obj (model R)

/-- The original model enters its actual whole specified fixed fiber. -/
def fixedObject (R : CommAlgCat.{0} ℤ) :
    FixedModels (P := theory) keptNames R (sharedData R).obj := ⟨model R, rfl⟩

/-- Independent scalings act identically on the retained sort, so the specified map qualifies as a
fixed change in Construction 7.5. -/
private theorem map_fixes (R : CommAlgCat.{0} ℤ) (a b : R) :
    NativeFixedReduct.Fixes (fixedReduct (P := theory) keptNames R) (fixedObject R) (fixedObject R)
      (nativeMap R a b) := by
  change (fixedReduct (P := theory) keptNames R).map (nativeMap R a b) ≫ 𝟙 _ = 𝟙 _
  rw [Category.comp_id]
  apply TensorDomainStructure.hom_ext
  intro s
  cases s
  rfl

/-- The complete native specified state is fixed on the retained whole datum. -/
def fixedMap (R : CommAlgCat.{0} ℤ) (a b : R) : fixedObject R ⟶ fixedObject R :=
  (NativeFixedReduct.homEquiv (fixedReduct (P := theory) keptNames R) (fixedObject R) (fixedObject R)).symm
    ⟨nativeMap R a b, map_fixes R a b⟩

/-- Collapsing a free sort is noninjective even while the actual specified shared datum is fixed. -/
theorem collapsedCarrier_notInjective (a : ℤ) :
    ¬ Function.Injective (((fixedMap (CommAlgCat.of ℤ ℤ) 0 a).val.hom.val (some false)).hom) := by
  intro injective
  have zero (x : ℤ) : ((fixedMap (CommAlgCat.of ℤ ℤ) 0 a).val.hom.val (some false)).hom x = 0 := by
    change (0 : ℤ) • x = 0
    exact zero_smul _ _
  exact Int.zero_ne_one (injective ((zero 0).trans (zero 1).symm))

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate
