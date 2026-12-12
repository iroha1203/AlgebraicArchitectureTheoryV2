import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePathComparisons
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedObservationComparisons

/-! # Original observation changes inside the indexed primitive groupoid -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared.ObservationExample

open CategoryTheory SemanticChanges
open NativeCopyingTotalConsumers.ObservationFixture (chosen)
open SheafPolynomialBasicExamples (base)

/-- Theorem 7.6. Read the complete primitive record from an actual
fixed observation change. -/
def record (H : object ⟶ object) : PrimitiveChanges chosen larger data :=
  ⟨object, object, recover chosen larger H⟩

/-- Theorem 7.6. The evaluation functor really returns the original
whole fixed change, including its index. -/
theorem evaluateRecord (H : object ⟶ object) :
    (primitiveEquivalence chosen larger data).functor.obj (record H) = change _ H :=
  congrArg (change _) ((primitiveFixedHomEquiv chosen larger object object).apply_symm_apply H)

/-- Theorem 7.6. A record with the same endpoints for each input
still retains its entire independent change coordinate. -/
private theorem record_injective {A : Type*} {B : A → A → Type*}
    {C : Type*} (a : A) (e : B a a ≃ C) :
    Function.Injective (fun h : C => (⟨a, a, e.symm h⟩ : Σ x y : A, B x y)) := by
  intro h k same
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at same
  exact e.symm.injective same

/-- The nonzero line distinguishes two records even though both have
the same pair of endpoints, theory and fixed shared value. -/
theorem differentRecords : record accepted ≠ record (𝟙 object) :=
  fun same => accepted_ne_id
    (record_injective (B := PrimitiveFixedChange chosen larger (data := data))
      object (primitiveFixedHomEquiv chosen larger object object) same)

end SHIGURE.PolynomialRealizations.FixedShared.ObservationExample
