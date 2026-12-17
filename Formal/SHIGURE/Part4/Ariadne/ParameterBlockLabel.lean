import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverRead

/-! # Vertex values in the comparison of Theorem 11.11 -/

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
variable (C : J → Plan k L R P) (v : P) {S : Set L.Candidate}
  {a b : Family C v S}

/-- The actual restored component of a symbolic reidentification. -/
def restoredLabel (F : Family C v S ⥤ Repair H L S) (f : a ⟶ b) (x : V) : R.A x :=
  (F.map f).vertex x

/-- The local symbolic label before recovery of a global arrow. -/
def storedLabel (f : a ⟶ b) (j : J) (x : (C j).U.vertices) : R.A x.val :=
  ((C j).vertex v (f.part j)).val x

variable (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (e : L.P.Fixed H)
  (eqn : ∀ i, atValue (C i).sys (C i).par v =
    actual k lin L (C i).O (C i).U H e)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))

/-- Decoding preserves the vertex labels in all charts. -/
theorem restoredLabel_eq (f : a ⟶ b) (j : J) (x : (C j).U.vertices) :
    restoredLabel C v (decode C v lin e eqn outside cover S) f x.val =
      storedLabel C v f j x :=
  decode_vertex C v lin e eqn outside cover f j x

end SHIGURE.Ariadne.Symbolic
