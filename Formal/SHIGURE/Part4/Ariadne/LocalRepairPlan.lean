import Formal.SHIGURE.Part4.Ariadne.LocalRepairData

/-! # Restriction of solutions in Theorem 11.6

## Implementation notes

Use the relative edge maps of (11.6) to preserve the prescribed zeros.
Checking the equation in the ambient face groups lets us restrict
solutions without imposing a separate fixed-face hypothesis on the frame.
-/

noncomputable section
namespace SHIGURE.Ariadne.LocalSolution
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- For strict agreement on an overlap in (11.6), it suffices to compare corrections. -/
theorem ext {a b : LocalSolution H P U} (h : a.h = b.h) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Restrict a local plan along a closed inclusion in (11.6).
Closure keeps both paths of each face in the smaller piece. -/
def restrict (a : LocalSolution H P W) (i : U.Sub W) : LocalSolution H P U where
  h := LocalKernel.res1 P R i a.h
  equation := by
    change U.d1 R (i.res1 R a.h.val) = -U.delta H
    rw [i.d1_res, a.equation, map_neg]
    exact congrArg Neg.neg (i.res2_cut R H.delta)

/-- At full permission in Theorem 11.6, the fixed edges supply
the vanishing condition for the global relative correction. -/
def ofGlobal (a : Solution H L Set.univ) (U : Closed K) : LocalSolution H L.P U where
  h := LocalKernel.cut1 L.P U R ⟨a.h.val, a.h.property.1⟩
  equation := by
    change U.d1 R (U.cut1 R a.h.val) = -U.delta H
    rw [U.d1_cut, a.equation, map_neg]
    rfl

/-- Restriction to the original piece preserves the entire plan in (11.6). -/
theorem restrict_refl (a : LocalSolution H P U) :
    a.restrict (Closed.Sub.refl U) = a := rfl

/-- The restriction of a plan to a smaller overlap is independent of the intermediate piece. -/
theorem restrict_trans (a : LocalSolution H P Z) (i : U.Sub W) (k : W.Sub Z) :
    (a.restrict k).restrict i = a.restrict (i.trans k) :=
  ext (LocalKernel.res1_trans P R i k a.h)

/-- A global plan gives strictly agreeing local plans on overlaps in (11.6). -/
theorem restrict_ofGlobal (a : Solution H L Set.univ) (i : U.Sub W) :
    (ofGlobal a W).restrict i = ofGlobal a U :=
  ext (LocalKernel.res1_cut L.P R i ⟨a.h.val, a.h.property.1⟩)

end SHIGURE.Ariadne.LocalSolution
