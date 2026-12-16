import Formal.SHIGURE.Part4.Ariadne.LocalKernelDefect
import Formal.SHIGURE.Part4.Ariadne.SectionsExtension
import Formal.SHIGURE.Part4.Ariadne.RepairCoordinate

/-! # Actual local repairs with all candidates allowed in Theorem 11.6

## Implementation notes

Only retained faces are tested. Pad the operations outside the piece
by the reference operations to use the original paths with their
original names. Strong cancellation determines the padded lifts too.
There are no choices of extra operations on the complement.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W : Closed K} {H : Frame K R} {L : Layout K}

/-- A local repair by lifts of core reselections, with reference padding. -/
structure LocalRepair (H : Frame K R) (P U : Closed K) where
  /-- The actual lifts. -/
  lift : ∀ e : Edge V, Vertical (p ⋙ q) (X e.2.1)
  /-- The corrected operations in the ambient category. -/
  op : Operations X
  /-- The lifts are over the specified core. -/
  over : ∀ e, projection p q _ (lift e) = R.core e
  /-- The operations are obtained by applying the lifts. -/
  factor : ∀ e, op e = R.original e ≫ arrow (lift e)
  /-- Only faces in the piece must commute. -/
  face : ∀ f : U.faces, Operations.path op (K.left f.val) ≫ arrow (H.compare f.val) =
    Operations.path op (K.right f.val)
  /-- No change on the fixed part. -/
  fixed : ∀ e ∈ P.edges, op e = R.base e
  /-- No extra data on omitted edges. -/
  outside : ∀ e ∉ U.edges, op e = R.base e

/-- Relative solutions use the defect of the original frame on this piece. -/
structure LocalSolution (H : Frame K R) (P U : Closed K) where
  /-- The corrections on retained edges, zero on fixed edges. -/
  h : LocalKernel.C1 P U R
  /-- The local face equation in the ambient groups of this piece. -/
  equation : U.d1 R h.val = -U.delta H

/-- When the reference faces are fixed, this is exactly the equation
in the relative group of (11.6). -/
theorem LocalSolution.relative (a : LocalSolution H P U) (e : P.Fixed H) :
    LocalKernel.d1 P U R a.h = -LocalKernel.defect P U H e :=
  Subtype.ext a.equation

/-- Supply actual lifts by the zero extension of the relative correction. -/
def LocalSolution.realize (a : LocalSolution H P U) : LocalRepair H P U where
  lift := R.newLift (extend _ U.edges a.h.val)
  op := U.adjusted R a.h.val
  over := R.newLift_over _
  factor := R.adjusted_eq _
  face := (U.adjusted_iff H _).mpr a.equation
  fixed e he := (R.adjusted_eq_base _ _).mpr
    (congrFun (show P.cut1 R (extend _ U.edges a.h.val) = 0 from
      (inflate _ P.edges U.edges a.h).property) ⟨e, he⟩)
  outside _ he := (R.adjusted_eq_base _ _).mpr (extend_out _ _ he)

end SHIGURE.Ariadne
