import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorGateExamples

/-! # Fixed tensor maps in constant and variable theory rows

The integral model admits a noninjective state collapse. Doubling the
prescribed carrier fails the fixedness condition in both total categories.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory Opposite TensorRealization

namespace NativeFixedTotalGate
open NativeGateExamples

/-- The original one-index test retains the actual nonempty fixed primitive vocabulary. -/
abbrev Index := Discrete PUnit

/-- The original integral coefficient algebra, with no change to its scalar map. -/
abbrev scalars : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℤ

/-- The entire original shared primitive structure, before forming any total fiber. -/
abbrev sharedData : TensorStructure scalars fixedSignature :=
  (fixedReduct (P := theory) fixedNames scalars).obj (model scalars)

/-- The original fixed integral model is an actual object of the total fixed-reduct category. -/
def object : ConstantFixedTotal (P := theory) Index fixedNames scalars sharedData :=
  constantFixedObject (P := theory) (J := Index) fixedNames scalars sharedData
    (show Index from Discrete.mk PUnit.unit) (fixedObject scalars)

/-- The original noninjective variable collapse enters the same actual total category while the entire shared primitive stays fixed. -/
def positive : object ⟶ object :=
  constantFixedEdge (P := theory) (J := Index) (A := fixedObject scalars) (B := fixedObject scalars)
    fixedNames scalars sharedData (𝟙 (show Index from Discrete.mk PUnit.unit)) (fixedMap scalars 0 3)

/-- The positive actual total map retains the whole original noninjective native map. -/
theorem positive_native : positive.val.fiber = (fixedMap scalars 0 3).val := rfl

/-- Doubling the original fixed carrier cannot enter this actual mixed/total fiber. -/
theorem wrongFixedMap_total_rejected : ¬ ∃ H : object ⟶ object, H.val.fiber = wrongFixedMap := by
  rintro ⟨H, equal⟩
  apply wrongFixedMap_rejected
  have fixed := (NativeFixedReduct.fixes_iff
    (constantTotalReduct (P := theory) Index fixedNames scalars) _ _ H.val).2 H.property
  change (fixedReduct (P := theory) fixedNames scalars).map H.val.fiber ≫ 𝟙 _ = 𝟙 _ at fixed
  rw [equal] at fixed
  exact fixed

end NativeFixedTotalGate
end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
open CategoryTheory TensorRealization NativeGateExamples NativeFixedTotalGate

/-- The actual one-index theory functor, before selecting a native realization. -/
def theories : Index ⥤ Presentation ℤ := (Functor.const Index).obj theory

/-- The original named fixed primitive language at every original theory index. -/
def names (i : Index) : Subsignature fixedSignature (theories.obj i).signature := fixedNames

/-- The original identity program represents every permitted arrow in this minimal theory-index test. -/
def representative {i l : Index} (_f : i ⟶ l) : Interpretation (theories.obj i) (theories.obj l) :=
  Interpretation.identity theory

/-- Each chosen original program is exactly the actual theory functor's quotient arrow. -/
theorem representative_eq {i l : Index} (f : i ⟶ l) : (representative f).arrow = theories.map f := rfl

/-- The raw shared triangle is extracted from the original program quotient's right-unit derivation, without a native square input. -/
def sharedWitness {i l : Index} (f : i ⟶ l) :
    ComparisonWitness ((representative f).comp (sharedNameInterpretation (names i) (names i)))
      (sharedNameInterpretation (names i) (names l)) :=
  Classical.choice (Quotient.exact (show
    (sharedNameInterpretation (names i) (names i)).arrow ≫ (representative f).arrow =
      (sharedNameInterpretation (names i) (names l)).arrow from Category.comp_id _))

/-- The same independently chosen model enters the actual variable-row total fiber. -/
def object : FixedTotal theories names representative representative_eq sharedWitness scalars sharedData :=
  fixedTotalObject theories names representative representative_eq sharedWitness scalars sharedData
    (show Index from Discrete.mk PUnit.unit) (fixedObject scalars)

/-- The original noninvertible H enters the general all-theory fixed total construction. -/
def positive : object ⟶ object :=
  fixedTotalVertical theories names representative representative_eq sharedWitness scalars sharedData
    (show Index from Discrete.mk PUnit.unit) (fixedMap scalars 0 3)

/-- The positive variable-row total arrow is exactly the original native H with the actual theory unit. -/
theorem positive_original : positive.val = NativeFixedReduct.verticalArrow (mixedModels theories scalars)
    (show Index from Discrete.mk PUnit.unit) (fixedMap scalars 0 3).val := rfl

/-- The original ambient doubling map is rejected by the actual all-theory fixed total, not merely its isolated fiber. -/
theorem wrongFixedMap_variable_total_rejected : ¬ ∃ H : object ⟶ object,
    H.val = NativeFixedReduct.verticalArrow (mixedModels theories scalars)
      (show Index from Discrete.mk PUnit.unit) wrongFixedMap := by
  rintro ⟨H, equal⟩
  apply wrongFixedMap_rejected
  exact fixedTotalVertical_reflect theories names representative representative_eq sharedWitness scalars
    sharedData (show Index from Discrete.mk PUnit.unit)
    (A := fixedObject scalars) (B := fixedObject scalars) H wrongFixedMap equal

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
