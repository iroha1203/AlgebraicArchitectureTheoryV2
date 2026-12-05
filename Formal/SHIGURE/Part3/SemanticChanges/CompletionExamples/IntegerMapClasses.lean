import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialNaturalModelExamples
import Mathlib.Algebra.Module.Equiv.Basic

/-! # Example 7.10(a): all integer linear maps and the actual square

## Implementation notes

The all-linear-map classification is mathlib's evaluation-at-one equivalence.
The square is the existing nonlinear primitive of the actual Part I model;
it also defines a model endomorphism by commuting with that primitive. Its
underlying set function fails integer linearity at one and two.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.CompletionExamples.IntegerMapClasses

open CategoryTheory
open ConstrainedChanges.PolynomialNaturalMaps

/-- Every integer-linear self-map is classified by the image of one, with both inverse laws. -/
def integerLinearEquiv : (ℤ →ₗ[ℤ] ℤ) ≃ ℤ :=
  (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).toEquiv

/-- The forward classification reads the original map at one. -/
theorem integerLinearEquiv_apply (f : ℤ →ₗ[ℤ] ℤ) : integerLinearEquiv f = f 1 := rfl

/-- The inverse scalar gives the original function `x ↦ a*x` on every integer. -/
theorem integerLinearEquiv_symm_apply (a x : ℤ) :
    integerLinearEquiv.symm a x = a * x := by
  change x • a = a * x
  exact mul_comm x a

/-- The complete linear class has the asserted scalar normal form on every input. -/
theorem integerLinear_apply (f : ℤ →ₗ[ℤ] ℤ) (x : ℤ) : f x = f 1 * x := by
  simpa only [smul_eq_mul, mul_one, mul_comm] using f.map_smul x (1 : ℤ)

/-- The bare square function is the existing actual integer model's primitive. -/
def integerSquare (x : ℤ) : ℤ :=
  (ModelExamples.model ℤ).obj.total () (Assignment.cons x Assignment.empty)

/-- Reading the actual primitive recovers the ordinary integer square. -/
theorem integerSquare_apply (x : ℤ) : integerSquare x = x ^ 2 := rfl

/-- The same nonlinear function is an actual endomorphism of the original
unary-square model, without imposing a module-preservation condition. -/
def squareModelEndomorphism : ModelExamples.model ℤ ⟶ ModelExamples.model ℤ :=
  ObjectProperty.homMk {
    onSort := fun _ (x : ℤ) => x ^ 2
    total_comm := fun _ _ => rfl
    relation_mem := fun r => nomatch r
    partial_mem := fun p => nomatch p
    partial_comm := fun p => nomatch p
    quantity_comm := fun q => nomatch q }

/-- The actual model arrow has precisely the original square as its carrier function. -/
theorem squareModelEndomorphism_apply (x : ℤ) :
    squareModelEndomorphism.hom.onSort () x = integerSquare x := rfl

/-- The actual nonlinear model arrow is absent from the entire integer-linear class. -/
theorem integerSquare_not_linear :
    ¬ ∃ f : ℤ →ₗ[ℤ] ℤ, ∀ x, f x = integerSquare x := by
  rintro ⟨f, hf⟩
  have one := hf 1
  change f 1 = (1 : ℤ) ^ 2 at one
  norm_num at one
  have two := hf 2
  change f 2 = (2 : ℤ) ^ 2 at two
  rw [integerLinear_apply f 2, one] at two
  norm_num at two

/-- The integer-linear class has genuine nonzero instances, in addition to its full classification. -/
theorem scalar_two_linear : integerLinearEquiv.symm 2 3 = (6 : ℤ) := by
  rw [integerLinearEquiv_symm_apply]
  norm_num

end SHIGURE.SemanticChanges.CompletionExamples.IntegerMapClasses
