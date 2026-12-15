import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentStage

/-!
# Differentials and simplicial operators in the full cotangent complex (C.1)

The zeroth face differentiates the label polynomial. The other faces
send a basis element to another basis element. These formulas specify
the normalized differential without assuming that every one-form is normalized.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory Algebra Algebra.Extension Simplicial PolynomialResolution
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The differential of a polynomial after base change to A. -/
def form (n : ℕ) (x : stage A (n+1)) : (presentation A n).CotangentSpace :=
  TensorProduct.tmul (presentation A n).Ring (1 : A)
    (KaehlerDifferential.D k (presentation A n).Ring x)

/-- Differentiation sends zero to zero. -/
theorem form_zero (n : ℕ) : form A n 0 = 0 := by
  unfold form
  rw [map_zero, TensorProduct.tmul_zero]

/-- A basis vector is the differential of the name of the label. -/
theorem basis_eq (n : ℕ) (x : stage A n) :
    (generators A n).cotangentSpaceBasis x = form A n (name A n x) :=
  (generators A n).cotangentSpaceBasis_apply x

/-- Differentials of variables are nonzero over a nonzero target. -/
theorem form_name_ne [Nontrivial A] (n : ℕ) (x : stage A n) :
    form A n (name A n x) ≠ 0 :=
  (basis_eq A n x) ▸ (generators A n).cotangentSpaceBasis.ne_zero x

/-- The operator on one-forms differentiates the polynomial pullback. -/
theorem operator_form {m n : ℕ} (f : Fin (m+1) →o Fin (n+1)) (x : stage A (n+1)) :
    CotangentSpace.map (operator A f) (form A n x) = form A m (pull A f x) := by
  unfold form
  rw [CotangentSpace.map_tmul, map_one]
  rfl

/-- Zeroth face on the basis in positive simplicial degrees. -/
theorem first_form (n : ℕ) (x : stage A (n+1)) :
    (forms A).δ (0 : Fin (n+2)) (form A (n+1) (name A (n+1) x)) = form A n x := by
  have h := operator_form A (m := n) (n := n+1)
    (SimplexCategory.δ (0 : Fin (n+2))).toOrderHom (name A (n+1) x)
  erw [first_face, evaluate_name] at h
  exact h

/-- Second face in degree one, where the label is evaluated in A. -/
theorem second_form (x : stage A 1) :
    (forms A).δ (1 : Fin 2) (form A 1 (name A 1 x)) =
      form A 0 (name A 0 (pull A (empty 1) x)) := by
  have h := operator_form A (m := 0) (n := 1)
    (SimplexCategory.δ (1 : Fin 2)).toOrderHom (name A 1 x)
  erw [second_face] at h
  exact h

end SHIGURE.Cotangent
