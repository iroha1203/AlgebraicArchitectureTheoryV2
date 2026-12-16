import Formal.SHIGURE.Part4.Ariadne.BinaryTest

/-! # Two prescribed loop repairs on the cover of Theorem 11.6

## Implementation notes

Take the whole presentation twice so that both repairs must satisfy
the face equation. With identity comparison the same loop value on
each side suffices. Keeping the common vertex free tests the square
against every possible vertical automorphism. Fixing that vertex
would force the comparison to be the identity in advance.
-/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- In the two-loop example of Theorem 11.6 the constant projection
allows any common value as an actual lift of both core identities. -/
def constantLoops (g : G) : LocalRepair (frame (1 : G)) freeLayout.P (Closed.whole cells) where
  lift e := (selection G).iota (coordinate e.2.1 g)
  op _ := g
  over e := projection_inclusion (p G) (𝟭 _) _ ((selection G).vertical (coordinate e.2.1 g))
  factor _ := (mul_one g).symm
  face _ := one_mul (g * 1)
  fixed _ h := False.elim h
  outside _ h := (h trivial).elim

/-- Read either named operation before restricting the repair in (11.6). -/
theorem constantLoops_op (g : G) (e : Edge (Quiver.SingleObj Bool)) :
    (constantLoops g).op e = g := rfl

/-- Theorem 11.6 example. The square at the first loop uses the same
component at both ends, so commutativity and cancellation detect the
common value even after restriction to the overlap. -/
theorem constantLoops_reident_iff (g h : G) :
    Nonempty ((constantLoops g).restrict ((Closed.whole cells).inter_left (Closed.whole cells)) ⟶
      (constantLoops h).restrict ((Closed.whole cells).inter_right (Closed.whole cells))) ↔
      g = h := by
  constructor
  · rintro ⟨f⟩
    have sq := f.square ⟨⟨vertex, vertex, false⟩, trivial, trivial⟩
    rw [LocalRepair.restrict_op, LocalRepair.restrict_op, constantLoops_op, constantLoops_op] at sq
    let a : G := arrow (f.app ⟨vertex, trivial, trivial⟩)
    change a * g = h * a at sq
    exact mul_left_cancel (sq.trans (mul_comm h a))
  · rintro rfl
    exact ⟨𝟙 _⟩

end SHIGURE.Ariadne.ReferenceExample
