import Formal.SHIGURE.Part4.Ariadne.RecodeGlobalBasis
import Formal.SHIGURE.Part4.Ariadne.RecodeGlobalSection
import Formal.SHIGURE.Part4.Ariadne.RecodeReference
import Formal.SHIGURE.Part4.Ariadne.RecodeExample

/-! # Mixing reference and cover changes in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Assembly Recode
universe u
variable (k : Type u) [Field k]

/-- A detour through a shifted reference leaves the same result even on
the automorphisms of the fully prohibited scope. -/
theorem detour (g : Multiplicative k) :
    let A := reference (frame (1 : Multiplicative k)) freeLayout ∅ (rightOnly g)
    changeTo (twoCopies k ∅) A ⋙ changeTo A (oneCopy k ∅) =
      changeTo (twoCopies k ∅) (oneCopy k ∅) :=
  Recode.trans _ _ _

/-- A nontrivial change of origin must give a nonzero coordinate on
the prohibited loop even though the actual operation is still fixed. -/
theorem detour_nonzero (g : Multiplicative k) (h : g ≠ 1) :
    let a := (twoCopies k ∅).put.obj (staticRepair (Multiplicative k))
    let A := reference (frame (1 : Multiplicative k)) freeLayout ∅ (rightOnly g)
    let t := (changeTo (twoCopies k ∅) A).obj a
    t.h (loopName true) ≠ 0 ∧
      (A.get.obj t).op (loopName true) = (selection (Multiplicative k)).base (loopName true) := by
  intro a A t
  have he : t.h (loopName true) = -(rightOnly g (loopName true)) :=
    (charts_reference_constraints _ (repeated_external k) (repeated_cover k).1.2
      (rightOnly g) a).2 ⟨loopName true, trivial⟩ (fun h => h)
  refine ⟨?_, (A.get.obj t).forbidden ⟨loopName true, trivial⟩ (fun h => h)⟩
  rw [he, neg_ne_zero]
  exact fun hz => h ((delta_iff g ()).mp ((delta_coordinate g ()).trans hz))

end SHIGURE.Ariadne.ReferenceExample
