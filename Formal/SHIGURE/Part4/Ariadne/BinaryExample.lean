import Formal.SHIGURE.Part4.Ariadne.BinaryData
import Formal.SHIGURE.Part4.Ariadne.PatchExample

/-! # A specified nonidentity overlap isomorphism in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable (G : Type u) [CommGroup G]

/-- Use the same local repair twice but identify its two restrictions by a shift. -/
def shiftedOverlap (g : G) :
    Binary.Overlap (frame (1 : G)) freeLayout.P boundary boundary :=
  ⟨localStatic G, localStatic G,
    asIso (Patch.restrictHom (boundary.inter_left boundary) (localShift G g))⟩

/-- The specified overlap isomorphism retains the entire shift. -/
theorem overlap_read (g : G) :
    arrow ((shiftedOverlap G g).iso.hom.app ⟨vertex, trivial, trivial⟩) = g := rfl

/-- A nonzero shift cannot be the identity component of a strict restriction. -/
theorem overlap_nontrivial (g : G) (hg : g ≠ 1) :
    (shiftedOverlap G g).iso.hom.app ⟨vertex, trivial, trivial⟩ ≠ 1 :=
  fun e => hg (congrArg arrow e)

end SHIGURE.Ariadne.ReferenceExample
