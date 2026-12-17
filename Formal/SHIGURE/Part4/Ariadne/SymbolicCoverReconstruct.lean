import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverRead

/-! # Applying the symbolic reconstruction on every edge in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber Assembly CategoryTheory Quiver
universe l o u v w t i j m n s r y
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  {P : Type y} [AddCommGroup P] [Module k P]

/-- The pair of local supports recovered by an actual chart. -/
theorem chart_pair (D : Chart k L H) (a : D.Obj) :
    Partition.split k L D.O D.U R (Space.correction k (D.get.obj a)) =
      (recov (actual k D.lin L D.O D.U H D.fixed) D.lift a.point).val := by
  have h := pair_encode k D.lin L D.O D.U H D.fixed D.lift (D.get.obj a)
  change (recov _ D.lift (D.put.obj (D.get.obj a)).point).val = _ at h
  rw [D.put_get] at h
  exact h.symm

/-- Recombine both supports using only the symbolic reconstruction.
Neither a frame nor an observed chart enters this formula. -/
def correction (C : Plan k L R P) (v : P) (a : C.Obj v) : Space.C1 k L.P C.U R :=
  (Partition.split k L C.O C.U R).symm
    ((recov (generate C.sys C.par) C.lift a.obj.point).val.1, a.obj.point.1.val.1)


variable (C : J → Plan k L R P) (v : P)
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (e : L.P.Fixed H)
  (eqn : ∀ i, atValue (C i).sys (C i).par v =
    actual k lin L (C i).O (C i).U H e)

/-- The correction on every edge computed by the generated formula
is the original correction read from the local chart. -/
theorem correction_eq (i : J) (a : (C i).Obj v) :
    Space.correction k ((chart C v lin e eqn i).get.obj ((localEval C v lin e eqn i).obj a)) =
      correction (C i) v a := by
  apply (Partition.split k L (C i).O (C i).U R).injective
  refine (chart_pair (chart C v lin e eqn i) _).trans ?_
  refine Eq.trans ?_ ((Partition.split k L (C i).O (C i).U R).apply_symm_apply _).symm
  exact Prod.ext (recover_to (C i).sys (C i).par (C i).lift v (eqn i) a)
    (public_to (C i).sys (C i).par (C i).lift v (eqn i) a)

end SHIGURE.Ariadne.Symbolic
