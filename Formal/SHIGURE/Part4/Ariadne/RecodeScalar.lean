import Formal.SHIGURE.Part4.Ariadne.RecodeDisplay
import Formal.SHIGURE.Part4.Ariadne.AssemblyEdgeTest
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Basis.SMul

/-! # Changing the input basis on a public loop in Theorem 11.7

## Implementation notes

Use the label isomorphism of the actual projection kernel to pull back
the rational basis vector 1, then scale it by 2. Every edge is a
candidate here, so changing a basis of the private kernel alone would
leave the only nonzero entry of each pair untouched.
-/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CellExample Module Recode

/-- The vertex basis with scalar label 1. -/
def basisOne (x : Quiver.SingleObj Bool) :
    Basis Unit ℚ ((selection (Multiplicative ℚ)).A x) :=
  (Basis.singleton Unit ℚ).map (scalarLine ℚ x).symm

/-- The vertex basis with scalar label 2. -/
def basisTwo (x : Quiver.SingleObj Bool) :
    Basis Unit ℚ ((selection (Multiplicative ℚ)).A x) :=
  (basisOne x).unitsSMul (fun _ => Units.mk0 (2 : ℚ) (by decide))

/-- Read the same vertical element from the public entry in any singleton basis. -/
theorem repeat_entry (b : ∀ x, Basis Unit ℚ ((selection (Multiplicative ℚ)).A x)) :
    (entries b (fun _ : Bool => repeatedChart ℚ) Set.univ (repeatGlue ℚ 1)
      true ⟨loopName true, trivial⟩).1 () =
      (b vertex).repr (coordinate vertex (Multiplicative.ofAdd (1 : ℚ))) () :=
  congrArg (fun a => (b vertex).repr a ()) (repeat_value ℚ 1 (loopName true))

/-- The public coefficient of the second loop in the original basis. -/
theorem repeat_entry_one :
    (entries basisOne (fun _ : Bool => repeatedChart ℚ) Set.univ (repeatGlue ℚ 1)
      true ⟨loopName true, trivial⟩).1 () = 1 :=
  (repeat_entry basisOne).trans (Basis.singleton_repr Unit ℚ 1 ())

/-- Doubling the input basis halves the public coefficient of that loop. -/
theorem repeat_entry_two :
    (entries basisTwo (fun _ : Bool => repeatedChart ℚ) Set.univ (repeatGlue ℚ 1)
      true ⟨loopName true, trivial⟩).1 () = 1 / 2 := by
  rw [repeat_entry, basisTwo, Basis.repr_unitsSMul]
  have h := (repeat_entry basisOne).symm.trans repeat_entry_one
  rw [h]
  change (2 : ℚ)⁻¹ * 1 = 1 / 2
  rw [mul_one, one_div]

/-- Every edge of the repeated chart is a candidate, so its whole internal
kernel vanishes over any field. -/
theorem repeat_internal_zero (k : Type*) [Field k]
    (a : Fiber.internal (Blocks.actual k (scalar_linear k) freeLayout
      (repeatedChart k).O (repeatedChart k).U (frame (1 : Multiplicative k))
      (repeatedChart k).fixed)) : a = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext d
  exact a.val.property d (fun h => h.1.2 trivial)

end SHIGURE.Ariadne.ReferenceExample
