import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverGlobal

/-! # All original labels in the symbolic comparison of Theorem 11.11 -/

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
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))

variable {S : Set L.Candidate}

/-- The local operation on every occurrence is the global restored operation. -/
theorem decode_operation (a : Family C v S) (i : J) (d : (C i).U.edges) :
    ((decode C v lin e eqn outside cover S).obj a).op d.val =
      ((chart C v lin e eqn i).get.obj ((localEval C v lin e eqn i).obj (a.point i))).op d.val :=
  Unify.recover_operation (chart C v lin e eqn) outside cover
    (evalObj C v lin e eqn a) i d

/-- The permitted and forbidden candidates both retain their exact values. -/
theorem decode_candidate (a : Family C v S) (i : J) (d : L.Candidate)
    (hd : d.val ∈ (C i).U.edges) :
    ((decode C v lin e eqn outside cover S).obj a).coord d.val =
      (C i).value v (a.point i) ⟨d.val, hd⟩ :=
  (Unify.recover_candidate (chart C v lin e eqn) outside cover
    (evalObj C v lin e eqn a) i d hd).trans (value_eval C v lin e eqn i (a.point i) _)

/-- Theorem 11.11. Recover the specified vertical comparison at every
shared vertex, including the automorphisms of each repair. -/
theorem decode_vertex {a b : Family C v S} (f : a ⟶ b) (i : J) (x : (C i).U.vertices) :
    ((decode C v lin e eqn outside cover S).map f).vertex x.val =
      ((C i).vertex v (f.part i)).val x := by
  refine (Unify.recover_label (chart C v lin e eqn) outside cover
    (evalMap C v lin e eqn f) i x).trans ?_
  exact congrFun (congrArg Subtype.val (vertex_eval C v lin e eqn i (f.part i))) x

end SHIGURE.Ariadne.Symbolic
