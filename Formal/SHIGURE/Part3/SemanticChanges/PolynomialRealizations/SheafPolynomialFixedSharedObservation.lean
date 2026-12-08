import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedObservationModel

/-! # The whole fixed polynomial observation accepts and rejects the original maps -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared.ObservationExample

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges
open LocallyFreePolynomialModels NativeFixedReduct
open NativeSetFixedTheory.ObservationExamples (values)
open NativeCopyingTotalConsumers.ObservationFixture (chosen point)
open SheafPolynomialBasicExamples (base unitPoint unitPoint_ne_zero)

/-- Read the original fixed-value component of the vertical map. -/
private theorem ambientChange_reduct (keepValue : Bool) :
    (totalReduct chosen larger base).map (ambientChange keepValue) =
      (namedReduct (T := vertexTheory) (larger.names point).val).map (carrierChange keepValue) :=
  ordinaryTotalReduct_vertical row (SharedModels base values)
    (reductTransformation chosen larger base) point (carrierChange keepValue)

/-- In the authored observation model only the designated value sort is fixed. -/
private theorem fixes_iff_value_component (keepValue : Bool) :
    Fixes (totalReduct chosen larger base) object object (ambientChange keepValue) ↔
      (if keepValue then 𝟙 line else 0) = 𝟙 line := by
  let reduced := namedReduct (X := base) (T := vertexTheory) (larger.names point).val
  have same : (reduced.map (carrierChange keepValue) ≫ eqToHom rfl = eqToHom rfl) ↔
      ∀ s : values.SortType, (carrierChange keepValue).onSort ((larger.names point).val.onSort s) = 𝟙 line := by
    exact namedReduct_fixes_iff (S := vertexTheory) (larger.names point).val rfl rfl (carrierChange keepValue)
  calc
    Fixes (totalReduct chosen larger base) object object (ambientChange keepValue) ↔
        reduced.map (carrierChange keepValue) ≫ eqToHom rfl = eqToHom rfl := by
      unfold Fixes
      rw [ambientChange_reduct]
    _ ↔ _ := same.trans (by
      constructor
      · intro h
        exact h ()
      · intro h s
        cases s
        exact h)

/-- The original state collapse belongs to the whole fixed change category. -/
def accepted : object ⟶ object :=
  (NativeFixedReduct.homEquiv (totalReduct chosen larger base) object object).symm
    ⟨ambientChange true, (fixes_iff_value_component true).2 rfl⟩

/-- The same state collapse with zero on the nonzero shared value cannot enter
the actual fixed category, although it is an original primitive-preserving map. -/
theorem rejectsChangedValue : ¬ ∃ H : object ⟶ object, H.val = ambientChange false := by
  rintro ⟨H, equal⟩
  have fixed := (fixes_iff (totalReduct chosen larger base) object object H.val).2 H.property
  rw [equal] at fixed
  have same : (0 : line ⟶ line) = 𝟙 line := (fixes_iff_value_component false).1 fixed
  let pullback := Scheme.Modules.pullback (𝟙 base)
  have witness := congrArg (fun f : line ⟶ line => unitPoint ≫ pullback.map f) same.symm
  exact unitPoint_ne_zero (by
    simpa only [pullback.map_id, pullback.map_zero, Category.comp_id, comp_zero] using witness)

end SHIGURE.PolynomialRealizations.FixedShared.ObservationExample
