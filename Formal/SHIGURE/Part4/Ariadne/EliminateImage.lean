import Formal.SHIGURE.Part4.Ariadne.EliminateSection
import Mathlib.LinearAlgebra.Span.Basic

/-! # Finite tests and generators in Theorem 11.7, step 5 -/

namespace SHIGURE.Ariadne.Eliminate
universe o u v
variable {k : Type o} [Field k] {X : Type u} {Y : Type v}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (D : X →ₗ[k] Y) [DecidableEq k]
  (cols : List X) (rows : List (Y →ₗ[k] k))
  (span : Submodule.span k {x | x ∈ cols} = ⊤)
  (sep : ∀ y y' : Y, (∀ a ∈ rows, a y = a y') → y = y')

/-- The effective field test of step 5 is applied only to scalar
discrepancies. There is no test on the ambient vector space. -/
def inImage (y : Y) : Bool :=
  let z := D (solve D cols rows y)
  rows.all (fun a => decide (a z = a y))

include span sep in
/-- Correctness of the finite image test for (11.9). Completeness uses
the supplied column spanning and row separation properties. -/
theorem inImage_iff (y : Y) :
    inImage D cols rows y = true ↔ y ∈ LinearMap.range D := by
  rw [image_iff D cols rows span sep]
  simp only [inImage, List.all_eq_true, decide_eq_true_eq]
  exact ⟨sep _ _, fun h a _ => congrArg a h⟩

omit [DecidableEq k] in
include span in
/-- Mapping the source generators produces a finite list spanning the
image of the internal differential in Theorem 11.7. -/
theorem image_generators :
    Submodule.span k {y | y ∈ cols.map D} = LinearMap.range D := by
  have eq : {y | y ∈ cols.map D} = D '' {x | x ∈ cols} := by
    ext y
    exact List.mem_map
  rw [eq, ← Submodule.map_span, span, LinearMap.range_eq_map]

include span sep in
/-- Apply the computed residual to the same finite generators to span
the internal kernel in (11.9), including the case of a zero kernel. -/
theorem kernel_generators :
    Submodule.span k {x | x ∈ cols.map (residual D (solve D cols rows))} = LinearMap.ker D :=
  (image_generators (residual D (solve D cols rows)) cols span).trans
    (kernel D cols rows span sep)

end SHIGURE.Ariadne.Eliminate
