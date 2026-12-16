import Formal.SHIGURE.Part4.Ariadne.MovedData
import Formal.SHIGURE.Part4.Ariadne.RepairLoopExample
import Formal.SHIGURE.Part4.Ariadne.RepairExample

/-! # The recorded presentation retains the actual vertex comparisons -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- A record can be made when the second loop is allowed. -/
theorem has_record (g : G) : Nonempty (Moved (frame g) layout Set.univ) :=
  ⟨(repair g).record⟩

/-- Changing vertex identifications cannot introduce a missing physical repair. -/
theorem no_record (g : G) (h : g ≠ 1) : IsEmpty (Moved (frame g) layout ∅) :=
  ⟨fun A => (no_repair g h).false A.original⟩

/-- Even with no edges allowed, the change of vertex coordinates can be nontrivial. -/
def loopRecord (g : G) : Moved (frame (1 : G)) freeLayout ∅ where
  original := staticRepair G
  shownDiagram := (staticRepair G).rigid.toCoreDiagram
  changeIso := (loopAction g).rigid.iso
  vertical x := map_arrow ((loopAction g).app x)

/-- The nontrivial change is detected by evaluation at the original vertex. -/
theorem loopRecord_ne (g : G) (h : g ≠ 1) :
    (loopRecord g).changeIso.hom.app (Shape.vertex cells vertex) ≠
      (staticRepair G).record.changeIso.hom.app (Shape.vertex cells vertex) := h

end SHIGURE.Ariadne.ReferenceExample
