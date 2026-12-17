import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverGroupoid
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverObjects

/-! # Reidentifications of generated families in Theorem 11.11 -/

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

variable {S : Set L.Candidate}

/-- The component of a comparison in the chart at v retains its vertex label. -/
theorem vertex_eval (i : J) {a b : (C i).Obj v} (f : a ⟶ b) :
    label ((localEval C v lin e eqn i).map f) = (C i).vertex v f :=
  label_to (C i).sys (C i).par (C i).lift v (eqn i) f

/-- Recording the comparison does not modify its value at any vertex. -/
theorem vertex_record (i : J) {a b : (chart C v lin e eqn i).Obj} (f : a ⟶ b) :
    (C i).vertex v ((localRecord C v lin e eqn i).map f) = label f :=
  label_from (C i).sys (C i).par (C i).lift v (eqn i) f

/-- Send the entire family of symbolic labels into the strict composition
of actual local charts, retaining agreement on every shared vertex. -/
def evalMap {a b : Family C v S} (f : a ⟶ b) :
    evalObj C v lin e eqn a ⟶ evalObj C v lin e eqn b where
  part i := (localEval C v lin e eqn i).map (f.part i)
  agree := by
    intro i j x hi hj
    change (label ((localEval C v lin e eqn i).map (f.part i))).val ⟨x, hi⟩ =
      (label ((localEval C v lin e eqn j).map (f.part j))).val ⟨x, hj⟩
    rw [vertex_eval, vertex_eval]
    exact f.agree i j x hi hj

/-- Conversely every matching family of local reidentifications is
recorded over the common parameter, including the stabilizers. -/
def recordMap {a b : Glue (chart C v lin e eqn) S} (f : a ⟶ b) :
    recordObj C v lin e eqn a ⟶ recordObj C v lin e eqn b where
  part i := (localRecord C v lin e eqn i).map (f.part i)
  agree := by
    intro i j x hi hj
    change ((C i).vertex v ((localRecord C v lin e eqn i).map (f.part i))).val ⟨x, hi⟩ =
      ((C j).vertex v ((localRecord C v lin e eqn j).map (f.part j))).val ⟨x, hj⟩
    rw [vertex_record, vertex_record]
    exact f.agree i j x hi hj

end SHIGURE.Ariadne.Symbolic
