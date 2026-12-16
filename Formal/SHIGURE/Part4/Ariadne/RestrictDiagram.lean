import Formal.SHIGURE.Part4.Ariadne.RestrictData
import Formal.SHIGURE.Part4.Ariadne.ScopeFixed

/-! # The restriction and reference diagrams of Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X}


namespace Closed
variable (P : Closed K)

/-- Local diagrams need face Laws only on the retained faces. -/
def localDiagram (op : Operations X) (cmp : ∀ f : K.F, X (K.tgt f) ≅ X (K.tgt f))
    (h : ∀ f ∈ P.faces, Operations.path op (K.left f) ≫ (cmp f).hom =
      Operations.path op (K.right f)) :
    Shape.Diagram P.skeleton (fun x : P.Point => X x.val) where
  op := P.localOps op
  cmp f := cmp f.val
  law f := by
    exact (congrArg (· ≫ (cmp f.val).hom) (P.localOps_path op (P.face _ f.property).1
      (P.face _ f.property).2.1 (K.left f.val) (P.face _ f.property).2.2.1)).trans
      ((h f.val f.property).trans (P.localOps_path op (P.face _ f.property).1
        (P.face _ f.property).2.1 (K.right f.val) (P.face _ f.property).2.2.2).symm)

/-- The fixed presentation maps to the full presentation by its named generators. -/
def inclusionDiagram : Shape.Diagram P.skeleton (fun x : P.Point => Shape.vertex K x.val) :=
  P.localDiagram (Shape.edge K) (Shape.comparison K) (fun f _ => Shape.face K f)

/-- The functor of indexing categories used to specify the fixed part in (8.2). -/
def index : Shape.J P.skeleton ⥤ Shape.J K := P.inclusionDiagram.extend

/-- On a vertex, restriction retains the original object. -/
theorem index_vertex (x : P.Point) :
    P.index.obj (Shape.vertex P.skeleton x) = Shape.vertex K x.val := rfl

/-- The actual image of each retained named edge. -/
theorem index_edge (e : Edge P.Point) :
    P.index.map (Shape.edge P.skeleton e) = Shape.edge K (P.forgetEdge e) :=
  P.inclusionDiagram.extend_edge e

/-- Every retained comparison is mapped to the given comparison, in both directions. -/
theorem index_comparison (f : P.skeleton.F) :
    P.index.mapIso (Shape.comparison P.skeleton f) = Shape.comparison K f.val :=
  P.inclusionDiagram.extend_comparison f

variable (H : Frame K R) (h : P.Fixed H)

/-- The reference operations give the fixed diagram on the entire closed part. -/
def fixedData : Shape.Diagram P.skeleton (fun x : P.Point => X x.val) :=
  P.localDiagram R.base (fun f => (H.compare f).val) h

/-- Reference functor for the fixed identification of Definition 8.11. -/
def fixedDiagram : Shape.J P.skeleton ⥤ E := (P.fixedData H h).extend

/-- Evaluation gives the actual reference operation on each fixed edge. -/
theorem fixedDiagram_edge (e : Edge P.Point) :
    (P.fixedDiagram H h).map (Shape.edge P.skeleton e) = R.base (P.forgetEdge e) :=
  (P.fixedData H h).extend_edge e

/-- The fixed functor has the specified comparison isomorphisms. -/
theorem fixedDiagram_comparison (f : P.skeleton.F) :
    (P.fixedDiagram H h).mapIso (Shape.comparison P.skeleton f) = (H.compare f.val).val :=
  (P.fixedData H h).extend_comparison f

end Closed
end SHIGURE.Ariadne
