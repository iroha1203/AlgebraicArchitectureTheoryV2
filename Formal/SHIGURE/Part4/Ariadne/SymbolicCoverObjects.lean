import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverFamily

/-! # Evaluation of compatible families in Theorem 11.11

## Implementation notes

Apply the local functors to entire points. Restricting to their public
entries would forget the private kernel coordinates. The public entries
alone suffice to transport the zero and overlap tests at every scope.
-/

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
variable (C : J → Plan k L R P) (v : P)
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (e : L.P.Fixed H)
  (eqn : ∀ i, atValue (C i).sys (C i).par v =
    actual k lin L (C i).O (C i).U H e)
  {S : Set L.Candidate}

/-- Evaluate a symbolic family in the actual charts of (11.8) using the
identification of the local block systems at the observed value. -/
def evalObj (a : Family C v S) : Glue (chart C v lin e eqn) S where
  point i := (localEval C v lin e eqn i).obj (a.point i)
  allowed := fun i d hi hd =>
    (value_eval C v lin e eqn i (a.point i) ⟨d.val, hi⟩).trans (a.allowed i d hi hd)
  agree := fun i j d hi hj =>
    (value_eval C v lin e eqn i (a.point i) ⟨d, hi⟩).trans
      ((a.agree i j d hi hj).trans (value_eval C v lin e eqn j (a.point j) ⟨d, hj⟩).symm)

/-- Record every chart point over the common parameter of Theorem 11.11,
retaining the permission set and the shared corrections of (11.8). -/
def recordObj (a : Glue (chart C v lin e eqn) S) : Family C v S where
  point i := (localRecord C v lin e eqn i).obj (a.point i)
  allowed := fun i d hi hd =>
    (value_record C v lin e eqn i (a.point i) ⟨d.val, hi⟩).trans (a.allowed i d hi hd)
  agree := fun i j d hi hj =>
    (value_record C v lin e eqn i (a.point i) ⟨d, hi⟩).trans
      ((a.agree i j d hi hj).trans (value_record C v lin e eqn j (a.point j) ⟨d, hj⟩).symm)

/-- The local inverses in Theorem 11.11 recover each actual solution
of (11.8), including all private coordinates. -/
theorem eval_recordObj (a : Glue (chart C v lin e eqn) S) :
    evalObj C v lin e eqn (recordObj C v lin e eqn a) = a := by
  apply Glue.ext
  funext i
  exact CategoryTheory.Functor.congr_obj
    (from_to (C i).sys (C i).par (C i).lift v (eqn i)) (a.point i)

/-- The inverse identity on the symbolic fiber in Theorem 11.11 ensures
that evaluation distinguishes all compatible families at this value. -/
theorem record_evalObj (a : Family C v S) :
    recordObj C v lin e eqn (evalObj C v lin e eqn a) = a := by
  apply Family.ext
  funext i
  exact CategoryTheory.Functor.congr_obj
    (to_from (C i).sys (C i).par (C i).lift v (eqn i)) (a.point i)

end SHIGURE.Ariadne.Symbolic
