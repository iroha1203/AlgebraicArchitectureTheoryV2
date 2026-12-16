import Formal.SHIGURE.Part4.Ariadne.PatchCoordinates

/-! # The difference of two prescribed repairs in Theorem 11.6

## Implementation notes

Subtract the two equations in the ambient face group of the piece.
The difference already belongs to the relative edge group. No extra
assumption on the defect at the fixed faces is needed here.
-/

noncomputable section
namespace SHIGURE.Ariadne.Gap
open CategoryTheory Quiver Limits
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- The target correction minus the source correction on a common piece. -/
def between (A B : LocalRepair H P U) : LocalKernel.C1 P U R :=
  B.solve.h - A.solve.h

/-- The vertex equation for the difference is exactly the target condition
on a translation between the two prescribed solutions of Theorem 11.6. -/
theorem d0_eq_between_iff (A B : LocalRepair H P U) (v : LocalKernel.C0 P U R) :
    LocalKernel.d0 P U R v = between A B ↔
      B.solve.h = A.solve.h + LocalKernel.d0 P U R v := by
  rw [between, eq_sub_iff_add_eq, add_comm, eq_comm]

/-- The two copies of the local defect cancel. -/
theorem closed (A B : LocalRepair H P U) :
    LocalKernel.d1 P U R (between A B) = 0 := by
  apply Subtype.ext
  change U.d1 R (B.solve.h.val - A.solve.h.val) = 0
  rw [map_sub, A.solve.equation, B.solve.equation, sub_self]

/-- The signed difference from (11.7), formed on the actual overlap. -/
def z (A : LocalRepair H P U) (B : LocalRepair H P W) :
    LocalKernel.C1 P (U.inter W) R :=
  between (A.restrict (U.inter_left W)) (B.restrict (U.inter_right W))

/-- Restrict each correction first, in the opposite order to the difference map of (11.6). -/
theorem z_eq (A : LocalRepair H P U) (B : LocalRepair H P W) :
    z A B = LocalKernel.res1 P R (U.inter_right W) B.solve.h -
      LocalKernel.res1 P R (U.inter_left W) A.solve.h := by
  unfold z between
  rw [Patch.edge_restrict, Patch.edge_restrict]

/-- The overlap cochain is a cocycle. -/
theorem z_closed (A : LocalRepair H P U) (B : LocalRepair H P W) :
    LocalKernel.d1 P (U.inter W) R (z A B) = 0 :=
  closed _ _

end SHIGURE.Ariadne.Gap
