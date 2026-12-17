import Formal.SHIGURE.Part4.Ariadne.EliminateSection
import Mathlib.LinearAlgebra.Basis.Basic

/-! # Supplying the finite basis data of Theorem 11.7, step 5 -/

namespace SHIGURE.Ariadne.Eliminate
universe o u v
variable {k : Type o} [Field k] {X : Type u} {Y : Type v}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (D : X →ₗ[k] Y)
open Module
variable {n m : ℕ} (b : Basis (Fin n) k X) (c : Basis (Fin m) k Y)

/-- Theorem 11.7, step 5. Listing the given source basis supplies all
columns needed for the pivot search, including when the list is empty. -/
theorem spans : Submodule.span k {x | x ∈ List.ofFn b} = ⊤ := by
  have eq : {x | x ∈ List.ofFn b} = Set.range b := by
    ext x
    exact List.mem_ofFn
  rw [eq, b.span_eq]

/-- Theorem 11.7, step 5. Equality on the supplied rows of the finite
target basis checks equality of vectors without a zero test on Y. -/
theorem separates (y y' : Y) (h : ∀ a ∈ List.ofFn c.coord, a y = a y') : y = y' := by
  apply c.ext_elem_iff.mpr
  intro i
  exact h (c.coord i) (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- Connect the supplied bases to the section of (11.9). This interface
uses the mathematical basis representation. The algorithm sectionMap
needs only the lists of actual vectors and row functions. -/
noncomputable def fromBases [DecidableEq k] : Blocks.Section D :=
  sectionMap D _ _ (spans b) (separates c)

end SHIGURE.Ariadne.Eliminate
