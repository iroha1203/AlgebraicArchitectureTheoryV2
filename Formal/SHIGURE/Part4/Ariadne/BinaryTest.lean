import Formal.SHIGURE.Part4.Ariadne.BinaryEssential
import Formal.SHIGURE.Part4.Ariadne.BinaryExample
import Formal.SHIGURE.Part4.Ariadne.CellDiagramWhole

/-! # Strictification of a nonidentity comparison on a cover in (11.6) -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable (G : Type u) [CommGroup G]

/-- The same operations are compatible with the full three-cell presentation. -/
def onWhole : LocalRepair (frame (1 : G)) freeLayout.P (Closed.whole cells) where
  lift := (staticRepair G).lift
  op := (staticRepair G).op
  over := (staticRepair G).over
  factor := (staticRepair G).factor
  face f := (staticRepair G).face f.val
  fixed := (staticRepair G).fixed
  outside _ _ := rfl

/-- The loop translation still acts on the whole presentation. -/
def wholeShift (g : G) : onWhole G ⟶ onWhole G where
  app x := (loopAction g).app x.val
  fixed _ h := False.elim h
  square e := (loopAction g).square e.val

/-- Two copies of the entire diagram with the specified shift on their overlap. -/
def wholeOverlap (g : G) :
    Binary.Overlap (frame (1 : G)) freeLayout.P (Closed.whole cells) (Closed.whole cells) :=
  ⟨onWhole G, onWhole G,
    asIso (Patch.restrictHom ((Closed.whole cells).inter_left _) (wholeShift G g))⟩

/-- Even with a genuine cover, the specified component can be nontrivial. -/
theorem whole_component (g : G) :
    arrow ((Binary.moveHom (wholeOverlap G g).fst (Binary.shift (wholeOverlap G g))).app
      ⟨vertex, trivial⟩) = g :=
  congrArg arrow (Binary.shift_app (wholeOverlap G g) ⟨vertex, trivial, trivial⟩)

/-- Every such comparison, including a nonidentity one, comes from a global repair up to iso. -/
theorem whole_recovered (g : G) :
    ∃ D : Repair (frame (1 : G)) freeLayout Set.univ,
      Nonempty (Binary.parts D (Closed.whole cells) (Closed.whole cells) ≅ wholeOverlap G g) := by
  have c : Closed.Covers (Mayer.pieces (Closed.whole cells) (Closed.whole cells)) :=
    ⟨fun _ => ⟨true, trivial⟩, fun _ => ⟨true, trivial⟩,
      fun _ => ⟨true, trivial⟩, fun _ => ⟨true, trivial⟩⟩
  exact (Binary.split_essSurj _ freeLayout _ _ c).mem_essImage (wholeOverlap G g)

end SHIGURE.Ariadne.ReferenceExample
