import Formal.SHIGURE.Part4.Ariadne.FiberInputMap
import Formal.SHIGURE.Part4.Ariadne.RepairInverse
import Formal.SHIGURE.Part4.Ariadne.ScopeArrow

/-! # Actual repairs in the complex of Construction 11.20

## Implementation notes

Use the actual relative defect and the standard universe lifts already
present in the scoped complex. The fixed face equation identifies the
solutions in Theorem 11.5 with the native corrections. Coherence is
needed only for closedness of the prescribed cochain.
 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory Quiver
universe u v w t i j m n s r l
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {X : V → E} {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {H : Frame K R}
variable (L : Layout K) (S : Set L.Candidate) (e : L.P.Fixed H)

/-- The relative defect in the degree-two group of the scoped complex. -/
def actualDefect : (L.scopedComplex H S).X 2 := ULift.up (L.P.defect H e)

include e in
/-- The actual relative defect is a cocycle for coherent data. -/
theorem actual_closed (a : H.Coherent) :
    (L.scopedComplex H S).d 2 3 (actualDefect L S e) = 0 := by
  rw [show (L.scopedComplex H S).d 2 3 = L.maps R S 2 from L.scoped_d H S 2]
  exact congrArg ULift.up (L.P.defect_closed H e a)

/-- The repair equation is exactly the native cochain equation. -/
theorem equation (b : L.C1 R S) :
    (L.scopedComplex H S).d 1 2 (ULift.up b) = -actualDefect L S e ↔
      R.d1 K b.val = -H.delta := by
  rw [show (L.scopedComplex H S).d 1 2 = L.maps R S 1 from L.scoped_d H S 1]
  exact (ULift.up.injEq _ _).to_iff.trans (L.equation_iff S H e b)

/-- This identification is bijective even when no repair exists. -/
def actualObjects : Solution H L S ≃ Object (L.scopedComplex H S) (actualDefect L S e) where
  toFun a := ⟨ULift.up a.h, (equation L S e a.h).mpr a.equation⟩
  invFun a := ⟨a.value.down, (equation L S e a.value.down).mp a.law⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SHIGURE.Ariadne.Recovery
