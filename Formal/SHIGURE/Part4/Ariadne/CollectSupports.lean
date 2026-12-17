import Formal.SHIGURE.Part4.Ariadne.AssemblyRead

/-! # Reading a correction on the two supports of (11.9)

## Implementation notes

The only operation after decoding a pair is addition in the given
coefficient space. Pass it explicitly so the algorithm need not depend
on the construction of the vertical groups in the ambient category.
-/

namespace SHIGURE.Ariadne.Collect
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (T : Chart k L H)
open Blocks Partition

/-- Theorem 11.7, step 5. Evaluate both cochains at the requested
edge and add in the kernel at its target. -/
def joinAt (add : ∀ x, R.A x → R.A x → R.A x)
    (z : Private k L T.O T.U R × Public k L T.O T.U R) (d : T.U.edges) : R.A d.val.2.1 :=
  add d.val.2.1 (z.1.val.val d) (z.2.val.val d)

/-- The two supports after decoding are exactly the projections of
the recovered repair. The private kernel entry is retained. -/
theorem supports (a : T.Obj) :
    (Fiber.recov (actual k T.lin L T.O T.U H T.fixed) T.lift a.point).val =
      split k L T.O T.U R (Space.correction k (T.get.obj a)) := by
  have h := Fiber.pair_encode k T.lin L T.O T.U H T.fixed T.lift (T.get.obj a)
  exact (congrArg (fun b : T.Obj =>
    (Fiber.recov (actual k T.lin L T.O T.U H T.fixed) T.lift b.point).val)
    (T.put_get a).symm).trans h

/-- Theorem 11.7, step 5. With coefficient addition, the sum of the
two decoded entries is the local correction supplied to finite search. -/
theorem join_recov (a : T.Obj) (d : T.U.edges) :
    joinAt T (fun _ x y => x + y)
      (Fiber.recov (actual k T.lin L T.O T.U H T.fixed) T.lift a.point).val d =
      (T.get.obj a).solve.h.val d := by
  rw [supports]
  exact congrArg (fun z : Space.C1 k L.P T.U R => z.val d)
    ((split k L T.O T.U R).symm_apply_apply (Space.correction k (T.get.obj a)))

end SHIGURE.Ariadne.Collect
