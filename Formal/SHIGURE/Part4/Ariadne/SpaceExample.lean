import Formal.SHIGURE.Part4.Ariadne.SpaceTerms
import Formal.SHIGURE.Part4.Ariadne.ScalarTest

/-! # Fixed and free loops over a field in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {k : Type u} [Field k]

/-- The actual correcting cochain is an element of the relative vector space. -/
def relativeRight (a : k) :
    Space.C1 k firstLoop boundary (selection (Multiplicative k)) :=
  onFace (Multiplicative.ofAdd a)

/-- Read the correcting label on the free loop. -/
theorem relativeRight_label (a : k) :
    scalarLabel k vertex ((relativeRight a).val ⟨⟨vertex, vertex, true⟩, trivial⟩) = a := rfl

/-- Scaling also preserves the forced zero on the fixed loop. -/
theorem scaled_fixed (r a : k) : (r • relativeRight a).val
    ⟨⟨vertex, vertex, false⟩, trivial⟩ = 0 :=
  (Piece.mem_relative (fibers (Multiplicative k)) firstLoop.edges _).mp
    (r • relativeRight a).property _ rfl

/-- A nonzero constant label on both loops fails the relative condition. -/
theorem constant_excluded (a : k) (ha : a ≠ 0) :
    (fun e : boundary.edges => coordinate e.val.2.1 (Multiplicative.ofAdd a)) ∉
      Space.C1 k firstLoop boundary (selection (Multiplicative k)) :=
  not_relative (Multiplicative.ofAdd a) ha

end SHIGURE.Ariadne.ReferenceExample
