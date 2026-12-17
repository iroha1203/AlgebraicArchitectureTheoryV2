import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverMap

/-! # Evaluation and recording on the entire cover in Theorem 11.11 -/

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

variable (S : Set L.Candidate)

/-- Evaluate a symbolic family in the charts at the observed value. -/
def specialize : Family C v S ⥤ Glue (chart C v lin e eqn) S where
  obj := evalObj C v lin e eqn
  map := evalMap C v lin e eqn
  map_id a := Assembly.Arrow.ext fun i => (localEval C v lin e eqn i).map_id (a.point i)
  map_comp f g := Assembly.Arrow.ext fun i =>
    (localEval C v lin e eqn i).map_comp (f.part i) (g.part i)

/-- Record the actual chart coordinates over the observed parameter. -/
def archive : Glue (chart C v lin e eqn) S ⥤ Family C v S where
  obj := recordObj C v lin e eqn
  map := recordMap C v lin e eqn
  map_id a := Comparison.ext fun i => (localRecord C v lin e eqn i).map_id (a.point i)
  map_comp f g := Comparison.ext fun i =>
    (localRecord C v lin e eqn i).map_comp (f.part i) (g.part i)

/-- All actual labels and points survive passage through the symbolic fiber. -/
theorem archive_specialize :
    archive C v lin e eqn S ⋙ specialize C v lin e eqn S = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (eval_recordObj C v lin e eqn) ?_
  intro a b f
  apply Assembly.Arrow.ext
  intro i
  apply Fiber.hom_ext
  change label ((localEval C v lin e eqn i).map
    ((localRecord C v lin e eqn i).map (f.part i))) = _
  rw [vertex_eval, vertex_record, Assembly.Arrow.comp_part, Assembly.Arrow.comp_part,
    label_comp, label_comp, Unify.transport_label, Unify.transport_label, zero_add, add_zero]
  rfl

end SHIGURE.Ariadne.Symbolic
