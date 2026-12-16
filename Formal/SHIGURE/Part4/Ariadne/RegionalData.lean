import Formal.SHIGURE.Part4.Ariadne.PatchCoordinates
import Formal.SHIGURE.Part4.Ariadne.CellDiagramUnion

/-! # A cover of a possibly proper region in Theorem 11.7

## Implementation notes

The union equality records coverage in all four degrees. In particular,
a face of the ambient diagram need not occur in any child when it lies
outside the target region. All restrictions here retain the reference
padding of the local repair model of Theorem 11.6.
-/

namespace SHIGURE.Ariadne.Regional
open CategoryTheory Quiver Piece
universe l u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P W : Closed K} {H : Frame K R} {L : Layout K} {J : Type l}
  (U : J → Closed K) (c : Closed.union U = W)

include c in
/-- The canonical inclusion into the specified parent. -/
theorem inside (i : J) : (U i).Sub W := c ▸ Closed.sub_union U i

include c in
/-- Every vertex in the parent has a representative, even if it is isolated. -/
theorem vertex (x : W.vertices) : ∃ i, x.val ∈ (U i).vertices := by
  apply Set.mem_iUnion.mp
  change x.val ∈ (Closed.union U).vertices
  rw [c]
  exact x.property

include c in
/-- Every edge used to check a comparison square belongs to a child. -/
theorem edge (e : W.edges) : ∃ i, e.val ∈ (U i).edges := by
  apply Set.mem_iUnion.mp
  change e.val ∈ (Closed.union U).edges
  rw [c]
  exact e.property

include c in
/-- The local repair equation is tested on all faces in the parent. -/
theorem face (f : W.faces) : ∃ i, f.val ∈ (U i).faces := by
  apply Set.mem_iUnion.mp
  change f.val ∈ (Closed.union U).faces
  rw [c]
  exact f.property

/-- Preserve the actual operations of all forbidden candidates retained in W. -/
def Allowed (L : Layout K) (S : Set L.Candidate) (A : LocalRepair H L.P W) : Prop :=
  ∀ (d : L.Candidate), d.val ∈ W.edges → d ∉ S → A.op d.val = R.base d.val

include c in
/-- The permission condition is detected on the children, including
candidate names having just one occurrence. -/
theorem allowed_iff (S : Set L.Candidate) (A : LocalRepair H L.P W) :
    Allowed L S A ↔ ∀ i, Allowed L S (A.restrict (inside U c i)) := by
  constructor
  · intro h i d hd hn
    exact (A.restrict_op _ ⟨d.val, hd⟩).trans (h d ((inside U c i).2.1 hd) hn)
  · intro h d hd hn
    obtain ⟨i, hi⟩ := edge U c ⟨d.val, hd⟩
    exact (A.restrict_op (inside U c i) ⟨d.val, hi⟩).symm.trans (h i d hi hn)

end SHIGURE.Ariadne.Regional
