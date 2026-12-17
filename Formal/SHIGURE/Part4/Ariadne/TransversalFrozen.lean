import Formal.SHIGURE.Part4.Ariadne.TransversalImpossible
import Formal.SHIGURE.Part4.Ariadne.TransversalZero
import Formal.SHIGURE.Part4.Ariadne.FiberExample
import Formal.SHIGURE.Part4.Ariadne.DemandExample

/-! # Empty family and empty support in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CellExample Transversal
universe u
variable (k : Type u) [Field k] (g : Multiplicative k)

/-- A nonidentity comparison of the two loops cannot be
realized when both loops must remain fixed. -/
theorem frozen_impossible (hg : g ≠ 1) :
    ¬ Nonempty (Repair (frame g) frozen Set.univ) := by
  rintro ⟨A⟩
  have he : A.op = (selection (Multiplicative k)).base :=
    funext fun d => A.fixed d trivial
  have h := A.face ()
  rw [he] at h
  exact hg ((delta_iff g ()).mp (((frame g).delta_zero_iff ()).mpr h))

/-- Holding the first loop fixed and making the second always allowed
leaves no witness. Freezing both loops instead produces a witness
with empty support for the same nonidentity comparison. -/
theorem empty_cases (hg : g ≠ 1) :
    family k rightAlways (selection (Multiplicative k)) (scalar_linear k)
        (H := frame g) (fixed_loop g) = ∅ ∧
    ∅ ∈ family k frozen (selection (Multiplicative k)) (scalar_linear k)
        (H := frame g) (fun _ h => False.elim h) :=
  ⟨family_zero k rightAlways (selection (Multiplicative k)) (scalar_linear k)
    (H := frame g) (fixed_loop g) (demand_always k g),
   empty_support k frozen (selection (Multiplicative k)) (scalar_linear k)
    (H := frame g) (fun _ h => False.elim h) cells_isFinite (frozen_impossible k g hg)⟩

end SHIGURE.Ariadne.ReferenceExample
