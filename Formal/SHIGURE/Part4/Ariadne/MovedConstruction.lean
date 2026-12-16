import Formal.SHIGURE.Part4.Ariadne.MovedData

/-! # Realizing arbitrary changes of vertex coordinates in Proposition 11.5a

## Implementation notes

Use the full vertex product, so a change can move fixed vertices
and the endpoints of forbidden edges. The cochain formula only
constructs the diagram. The output includes the natural isomorphism
on the entire category and the original repair.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


namespace Repair
variable (A : Repair H L S) (b : R.C0)

/-- Changing the vertex coordinates keeps every face Law. -/
theorem moved_equation :
    R.d1 K (A.coord + R.d0 b) = -H.delta := by
  rw [map_add, H.d1_d0, add_zero]
  apply (H.adjusted_iff A.coord).mp
  rw [A.adjusted_coord]
  exact A.face

/-- The diagram obtained from a change of coordinates before fixing any edges. -/
def movedDiagram : CoreDiagram H where
  data := ⟨R.adjusted (A.coord + R.d0 b), fun f => (H.compare f).val,
    (H.adjusted_iff _).mpr (A.moved_equation b)⟩
  compare _ := rfl
  admissible e := R.admissible_of_lift e _ (R.newLift _ e)
    (R.newLift_over _ e) (R.adjusted_eq _ e)

/-- The original operation and its changed presentation make the prescribed square. -/
theorem moved_edge (e : Edge V) :
    A.op e ≫ R.act (b e.2.1) = R.act (b e.1) ≫ (A.movedDiagram b).data.op e := by
  rw [← A.adjusted_coord]
  exact (R.square_edge_iff A.coord (A.coord + R.d0 b) b e).mpr rfl

/-- The actual natural isomorphism uses each specified vertex coordinate. -/
def moveIso : A.rigid.diagram ≅ (A.movedDiagram b).diagram := by
  refine NatIso.ofComponents (fun x => (R.vertical (b x.as)).val) ?_
  intro x y g
  refine (Shape.naturality_iff A.rigid.diagram (A.movedDiagram b).diagram
    (fun x => R.act (b x))).mpr ⟨?_, ?_⟩ x.as y.as g
  · intro x y e
    change A.rigid.diagram.map (Shape.edge K ⟨x, y, e⟩) ≫ R.act (b y) =
      R.act (b x) ≫ (A.movedDiagram b).diagram.map (Shape.edge K ⟨x, y, e⟩)
    rw [A.rigid.toCoreDiagram.diagram_edge, (A.movedDiagram b).diagram_edge]
    exact A.moved_edge b ⟨x, y, e⟩
  · intro f
    change (A.rigid.diagram.mapIso (Shape.comparison K f)).hom ≫ R.act (b (K.tgt f)) =
      R.act (b (K.tgt f)) ≫ ((A.movedDiagram b).diagram.mapIso (Shape.comparison K f)).hom
    rw [A.rigid.toCoreDiagram.diagram_comparison, (A.movedDiagram b).diagram_comparison]
    exact (H.central f (b (K.tgt f))).symm

/-- Realize a change, retaining the original repair as part of the record. -/
def moveRecord : Moved H L S where
  original := A
  shownDiagram := A.movedDiagram b
  changeIso := A.moveIso b
  vertical x := R.act_map (b x)

/-- Reading a component gives the specified kernel element on the nose. -/
theorem moveRecord_app (x : V) :
    (A.moveRecord b).changeIso.hom.app (Shape.vertex K x) = R.act (b x) := rfl

end Repair
end SHIGURE.Ariadne
