import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverPlan

/-! # Evaluation into actual local charts in Theorem 11.11 -/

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

/-- The chart of Theorem 11.7 with its original generated section.
The input equality compares only the primitive block systems. -/
def chart (i : J) : Chart k L H where
  U := (C i).U
  O := (C i).O
  lin := lin
  fixed := e
  lift := sectionAt (C i).sys (C i).par (C i).lift v (eqn i)

/-- Evaluate the local symbolic point and its comparisons. -/
def localEval (i : J) : (C i).Obj v ⥤ (chart C v lin e eqn i).Obj :=
  toActual (C i).sys (C i).par (C i).lift v (eqn i)

/-- Place a local chart over the symbolic parameter. -/
def localRecord (i : J) : (chart C v lin e eqn i).Obj ⥤ (C i).Obj v :=
  fromActual (C i).sys (C i).par (C i).lift v (eqn i)

/-- Every public edge, including every forbidden candidate, is unchanged. -/
theorem value_eval (i : J) (a : (C i).Obj v) (d : (C i).U.edges) :
    (chart C v lin e eqn i).value ((localEval C v lin e eqn i).obj a) d =
      (C i).value v a d := by
  have h := public_to (C i).sys (C i).par (C i).lift v (eqn i) a
  exact congrFun (congrArg Subtype.val (congrArg Subtype.val h)) d

/-- In the reverse direction the same public edge is recorded. -/
theorem value_record (i : J) (a : (chart C v lin e eqn i).Obj) (d : (C i).U.edges) :
    (C i).value v ((localRecord C v lin e eqn i).obj a) d =
      (chart C v lin e eqn i).value a d := by
  have h := public_from (C i).sys (C i).par (C i).lift v (eqn i) a
  exact congrFun (congrArg Subtype.val (congrArg Subtype.val h)) d

end SHIGURE.Ariadne.Symbolic
