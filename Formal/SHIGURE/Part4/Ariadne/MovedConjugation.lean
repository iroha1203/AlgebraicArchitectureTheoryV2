import Formal.SHIGURE.Part4.Ariadne.MovedData

/-! # Transport of operations and comparisons in Proposition 11.5a

## Implementation notes

Read the kernel elements from the recorded natural isomorphism. Its
naturality on the presented category gives one formula for all arrows.
Only the original repair supplies the reference values on fixed and
forbidden edges, so both endpoint changes remain in the displayed values.
-/

noncomputable section
namespace SHIGURE.Ariadne.Moved
open CategoryTheory
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells V}
  {R : Selection p q X} {L : Layout K} {S : Set L.Candidate} {H : Frame K R}
  (A : Moved H L S)

/-- The vertex change in Proposition 11.5a lies in the projection kernel
by the verticality condition on the recorded isomorphism. -/
def theta (x : V) : Vertical p (X x) :=
  ⟨A.changeIso.app (Shape.vertex K x), Aut.ext (A.vertical x)⟩

/-- Evaluate the kernel element of `Moved.theta` in the ambient category. -/
theorem arrow_theta (x : V) :
    arrow (A.theta x) = A.changeIso.hom.app (Shape.vertex K x) := rfl

/-- Naturality of `Moved.changeIso` determines the displayed value of
every arrow from the repair and the two vertex changes. -/
theorem map_conjugation {x y : V} (g : Shape.vertex K x ⟶ Shape.vertex K y) :
    A.shownDiagram.diagram.map g =
      (A.theta x).val.inv ≫ A.original.rigid.diagram.map g ≫ arrow (A.theta y) :=
  (Iso.eq_inv_comp (A.theta x).val).mpr (A.changeIso.hom.naturality g).symm

/-- Proposition 11.5a transports each actual operation along the recorded change. -/
theorem conjugation (e : Edge V) :
    A.shownDiagram.data.op e =
      (A.theta e.1).val.inv ≫ A.original.op e ≫ arrow (A.theta e.2.1) := by
  have h := A.map_conjugation (x := e.1) (y := e.2.1) (Shape.edge K e)
  rw [A.shownDiagram.diagram_edge, A.original.rigid.toCoreDiagram.diagram_edge] at h
  exact h

/-- The fixed part of Proposition 11.5a carries the transported reference
operations by the fixed-edge condition of Definition 11.4. -/
theorem fixed (e : Edge V) (he : e ∈ L.P.edges) :
    A.shownDiagram.data.op e =
      (A.theta e.1).val.inv ≫ R.base e ≫ arrow (A.theta e.2.1) := by
  rw [A.conjugation, A.original.fixed e he]

/-- The forbidden-edge record of Proposition 11.5a follows from the
original repair condition even when both endpoint changes are nontrivial. -/
theorem forbidden (e : L.Candidate) (he : e ∉ S) :
    A.shownDiagram.data.op e.val =
      (A.theta e.val.1).val.inv ≫ R.base e.val ≫ arrow (A.theta e.val.2.1) := by
  rw [A.conjugation, A.original.forbidden e he]

/-- Proposition 11.5a transports the entire designated comparison
isomorphism by the change at its vertex. -/
theorem comparison (f : K.F) :
    A.shownDiagram.data.cmp f =
      (A.theta (K.tgt f)).val.symm ≪≫ (H.compare f).val ≪≫ (A.theta (K.tgt f)).val := by
  have h := A.map_conjugation (Shape.comparison K f).hom
  change (A.shownDiagram.diagram.mapIso (Shape.comparison K f)).hom =
    (A.theta (K.tgt f)).val.inv ≫
      (A.original.rigid.diagram.mapIso (Shape.comparison K f)).hom ≫
        arrow (A.theta (K.tgt f)) at h
  rw [A.shownDiagram.diagram_comparison, A.original.rigid.toCoreDiagram.diagram_comparison] at h
  rw [A.shownDiagram.compare]
  exact Iso.ext h

end SHIGURE.Ariadne.Moved
