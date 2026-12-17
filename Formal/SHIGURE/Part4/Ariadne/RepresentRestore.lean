import Formal.SHIGURE.Part4.Ariadne.RepresentReference

/-! # Returning from a shifted reference to edge and vertex arrays -/

namespace SHIGURE.Ariadne.Represent
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (C : J → Chart k L H)
  (out : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  {S : Set L.Candidate}
  (cover : Closed.Covers (fun i => (C i).U)) (a : R.C1)
open Recode

/-- Step 5 of Theorem 11.7. Adding the shift pointwise gives the
entire correction needed to compute coordinates on a new cover.
In particular this supplies private as well as candidate entries. -/
theorem from_reference (t : Anchored H L S a) (i : J) (d : (C i).U.edges) :
    let F := changeTo (reference H L S a) (charts C out cover S)
    t.h d.val + a d.val =
      ((C i).get.obj ((F.obj t).point i)).solve.h.val d :=
  (congrFun (anchored_inverse_coord H L S a t) d.val).symm.trans
    (Unify.correction (C i) ((anchoredEquivalence H L S a).inverse.obj t) d).symm

/-- Step 5. Returning to chart coordinates copies the supplied
label at every occurrence of the vertex in the new cover. -/
theorem from_reference_label {t u : Anchored H L S a} (f : t ⟶ u)
    (i : J) (x : (C i).U.vertices) :
    let F := changeTo (reference H L S a) (charts C out cover S)
    f.b.val x.val = (Fiber.label ((F.map f).part i)).val x := rfl

end SHIGURE.Ariadne.Represent
