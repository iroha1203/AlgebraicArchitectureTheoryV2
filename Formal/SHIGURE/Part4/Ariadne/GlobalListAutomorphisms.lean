import Formal.SHIGURE.Part4.Ariadne.GlobalListArrows
import Formal.SHIGURE.Part4.Ariadne.RepairLoopExample
import Formal.SHIGURE.Part4.Ariadne.ScalarTest

/-! # Distinct automorphism entries in the direct enumeration -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Space GlobalList
universe u
variable (k : Type u) [Field k] [DecidableEq k]
  [Fintype (G0 k freeLayout.P (selection (Multiplicative k)))]
  (xs : List (G1 k freeLayout.P (selection (Multiplicative k)) →ₗ[k] k))
  (sx : ∀ a b : G1 k freeLayout.P (selection (Multiplicative k)),
    (∀ f ∈ xs, f a = f b) → a = b)

/-- Step 5 of Theorem 11.7. In the empty scope, the identity and
the nontrivial simultaneous translation give distinct entries of
the same finite set of arrows on the actual two-loop repair. -/
theorem different_entries (g : Multiplicative k) (hg : g ≠ 1) :
    let A := staticRepair (Multiplicative k)
    let e := arrowEquiv xs (scalar_linear k) A A sx
    (e.symm (loopAction g)).val ≠ (e.symm (𝟙 A)).val := by
  intro A e h
  have he := e.symm.injective (Subtype.ext h)
  apply detected_action g hg
  rw [he, CategoryTheory.Functor.map_id]

end SHIGURE.Ariadne.ReferenceExample
