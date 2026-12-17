import Formal.SHIGURE.Part4.Ariadne.RecodeReference

/-! # Computing a change of reference edges in Theorem 11.7 -/

namespace SHIGURE.Ariadne.Represent

/-- Step 5. On one named edge, add the old shift and subtract the
new one. The group operations are supplied as computational inputs. -/
def shift {X : Type*} [AddCommGroup X] (h a a' : X) : X := h + a - a'

end SHIGURE.Ariadne.Represent

namespace SHIGURE.Ariadne.Represent
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  {S : Set L.Candidate}
open Recode
variable (a a' : R.C1)

/-- Step 5. The finite arithmetic implements the affine comparison
also at fixed or forbidden edges. No relative condition is imposed
on the two input references. -/
theorem shifted (t : Anchored H L S a) (d : Edge V) :
    shift (t.h d) (a d) (a' d) =
      ((changeTo (reference H L S a) (reference H L S a')).obj t).h d :=
  (congrFun (reference_shift a a' t) d).symm

/-- Step 5. The original vertex array is copied pointwise, including
automorphisms acting trivially on the correction. -/
theorem unchanged {t u : Anchored H L S a} (f : t ⟶ u) (x : V) :
    f.b.val x = ((changeTo (reference H L S a) (reference H L S a')).map f).b.val x :=
  congrFun (congrArg Subtype.val (reference_shift_label a a' f).symm) x

end SHIGURE.Ariadne.Represent
