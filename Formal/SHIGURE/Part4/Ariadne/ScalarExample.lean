import Formal.SHIGURE.Part4.Ariadne.ScalarData
import Formal.SHIGURE.Part4.Ariadne.ReferenceExample
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The actual loop kernel as a one-dimensional vector space in Theorem 11.7

## Implementation notes

Use the multiplicative presentation of the additive group of the field.
Read back the scalar through the physical action of the loop. Transport
the module structure only, keeping the existing addition on the kernel.
-/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable (k : Type u) [Field k]

/-- Read the label of the automorphism acting over the identity. -/
def scalarLabel (x : Quiver.SingleObj Bool) :
    (selection (Multiplicative k)).A x ≃+ k where
  toFun a := Multiplicative.toAdd ((selection (Multiplicative k)).act a)
  invFun a := coordinate x (Multiplicative.ofAdd a)
  left_inv _ := (selection (Multiplicative k)).act_injective rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Let the field act on labels of the actual vertical subgroup. -/
scoped instance scalarModule (x : Quiver.SingleObj Bool) :
    Module k ((selection (Multiplicative k)).A x) :=
  (scalarLabel k x).module k

/-- The label map is a linear isomorphism over the original field. -/
def scalarLine (x : Quiver.SingleObj Bool) :
    (selection (Multiplicative k)).A x ≃ₗ[k] k :=
  { scalarLabel k x with map_smul' := fun r a =>
      (scalarLabel k x).apply_symm_apply (r • scalarLabel k x a) }

/-- The example also satisfies the finite dimension assumption. -/
theorem scalar_finite (x : Quiver.SingleObj Bool) :
    FiniteDimensional k ((selection (Multiplicative k)).A x) :=
  (scalarLine k x).symm.finiteDimensional

/-- The identity transport is linear on both named edges. -/
theorem scalar_linear (e : Edge (Quiver.SingleObj Bool)) (r : k)
    (a : (selection (Multiplicative k)).A e.1) :
    (selection (Multiplicative k)).edgeRho e (r • a) =
      r • (selection (Multiplicative k)).edgeRho e a := by
  rw [Selection.edgeRho, rho_eq_self, rho_eq_self]

/-- Transport along either path preserves a nonzero kernel element. -/
theorem scalar_nonzero (a : Quiver.Path vertex vertex) :
    Scalar.transport k (scalar_linear k) (frame (1 : Multiplicative k)) a
      (coordinate vertex (Multiplicative.ofAdd (1 : k))) ≠ 0 := by
  rw [Scalar.transport_apply, rho_eq_self]
  intro h
  have e := congrArg (scalarLabel k vertex) h
  rw [map_zero] at e
  exact one_ne_zero e

end SHIGURE.Ariadne.ReferenceExample
