import Formal.SHIGURE.Part4.Ariadne.SectionsData
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.Pi

/-! # Relative vector spaces of Theorem 11.7

## Implementation notes

Keep exactly the additive subgroup used by the actual relative
equation. Closure under scalar multiplication follows by evaluating
on the fixed coordinates. Thus the later linear maps need no choice
of bases or transport through an abstract group isomorphism.
-/

noncomputable section
namespace SHIGURE.Ariadne.Space
open Piece
universe o u v
variable (k : Type o) [Field k] {I : Type u}
  (A : I → Type v) [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
  (P U : Set I)

/-- The global relative space at a given degree. -/
def ambient : Submodule k (∀ i, A i) where
  toAddSubmonoid := (Global A P).toAddSubmonoid
  smul_mem' r x hx := by
    change cut A P x = 0 at hx
    change r • cut A P x = 0
    rw [hx, smul_zero]

/-- The relative space on the piece, with the original kernel of restriction. -/
def localSpace : Submodule k (Values A U) where
  toAddSubmonoid := (Relative A P U).toAddSubmonoid
  smul_mem' r x hx := by
    refine (mem_relative A P _).mpr fun i hi => ?_
    rw [Pi.smul_apply, (mem_relative A P _).mp hx i hi, smul_zero]

/-- Recover the global additive subgroup of Construction 11.2. -/
theorem ambient_add : (ambient k A P).toAddSubgroup = Global A P := rfl

/-- Recover the group on the right hand side of the local equations in (11.6). -/
theorem localSpace_add : (localSpace k A P U).toAddSubgroup = Relative A P U := rfl

variable [Finite I] [∀ i, FiniteDimensional k (A i)]

/-- Finitely many cells with finite-dimensional kernels give finite-dimensional inputs. -/
theorem ambient_finite : FiniteDimensional k (ambient k A P) := by
  letI := Fintype.ofFinite I
  infer_instance

/-- The same argument applies to every piece without a separate dimension assumption. -/
theorem localSpace_finite : FiniteDimensional k (localSpace k A P U) := by
  letI := Fintype.ofFinite U
  infer_instance

end SHIGURE.Ariadne.Space
