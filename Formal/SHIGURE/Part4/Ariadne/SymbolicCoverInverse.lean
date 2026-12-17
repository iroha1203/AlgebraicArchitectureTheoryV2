import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverFunctor

/-! # The symbolic cover is recovered in Theorem 11.11 -/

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

/-- Vertex labels determine every reidentification, including all
automorphisms of a fixed symbolic solution. -/
theorem vertex_ext (i : J) {a b : (C i).Obj v} {f g : a ⟶ b}
    (h : (C i).vertex v f = (C i).vertex v g) : f = g :=
  ObjectProperty.hom_ext _ (Fiber.hom_ext h)

/-- Composition of symbolic comparisons adds their original labels. -/
theorem vertex_comp (i : J) {a b d : (C i).Obj v} (f : a ⟶ b) (g : b ⟶ d) :
    (C i).vertex v (f ≫ g) = (C i).vertex v f + (C i).vertex v g := rfl

/-- Theorem 11.11. Evaluation followed by recording is also the
identity on the symbolic side, for every permission set. -/
theorem specialize_archive :
    specialize C v lin e eqn S ⋙ archive C v lin e eqn S = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (record_evalObj C v lin e eqn) ?_
  intro a b f
  apply Comparison.ext
  intro i
  apply vertex_ext C v i
  change (C i).vertex v ((localRecord C v lin e eqn i).map
    ((localEval C v lin e eqn i).map (f.part i))) = _
  rw [vertex_record, vertex_eval, Comparison.comp_part, Comparison.comp_part,
    vertex_comp, vertex_comp, Comparison.transport_label, Comparison.transport_label,
    zero_add, add_zero]
  rfl

end SHIGURE.Ariadne.Symbolic
