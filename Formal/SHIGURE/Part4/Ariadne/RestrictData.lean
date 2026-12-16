import Formal.SHIGURE.Part4.Ariadne.ShapeRecovery
import Formal.SHIGURE.Part4.Ariadne.CellDiagramClosed

/-! # The fixed shape used by Proposition 11.5a

## Implementation notes

Include isolated fixed vertices, and restrict the edge set independently.
Using the full subcategory on the vertices would retain too many arrows.
The presented category depends only on the generators and relations in
dimensions zero to two. We use the two-skeleton of the closed part for
this purpose. Its three-cells are not needed to present the category.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}


namespace Closed
variable (P : Closed K)

/-- A retained vertex. -/
structure Point where
  /-- The original vertex name. -/
  val : V
  /-- Membership in the chosen closed part. -/
  mem : val ∈ P.vertices

/-- Exactly the retained edges between each pair of retained vertices. -/
instance pointQuiver : Quiver.{v} P.Point where
  Hom x y := {e : x.val ⟶ y.val // (⟨x.val, y.val, e⟩ : Edge V) ∈ P.edges}

/-- Regard a supported path as a path in the restricted quiver.
The separate membership hypotheses handle empty paths. -/
def insidePath {x : V} (hx : x ∈ P.vertices) :
    {y : V} → (hy : y ∈ P.vertices) → (b : Path x y) → Along P.edges b →
      Path (⟨x, hx⟩ : P.Point) (⟨y, hy⟩ : P.Point)
  | _, _, .nil, _ => .nil
  | _, _, .cons b e, h =>
    (insidePath hx (P.edge _ h.2).1 b h.1).cons ⟨e, h.2⟩

/-- The two-skeleton used for the category of the fixed part. -/
def skeleton : Cells.{u,v,_,0} P.Point where
  F := P.faces
  src f := ⟨K.src f.val, (P.face _ f.property).1⟩
  tgt f := ⟨K.tgt f.val, (P.face _ f.property).2.1⟩
  left f := P.insidePath _ _ (K.left f.val) (P.face _ f.property).2.2.1
  right f := P.insidePath _ _ (K.right f.val) (P.face _ f.property).2.2.2
  G := Empty
  start g := g.elim
  finish g := g.elim
  initial g := g.elim
  final g := g.elim
  upper g := g.elim
  lower g := g.elim

/-- Forget the membership proofs of an edge without identifying its endpoints. -/
def forgetEdge (e : Edge P.Point) : Edge V := ⟨e.1.val, e.2.1.val, e.2.2.val⟩

/-- Restrict a given operation family on the original vertices. -/
def localOps (op : Operations X) : Operations (fun x : P.Point => X x.val) :=
  fun e => op (P.forgetEdge e)

/-- Evaluation of any supported word agrees with its original evaluation. -/
theorem localOps_path (op : Operations X) (hx : x ∈ P.vertices) (hy : y ∈ P.vertices)
    (b : Path x y) (h : Along P.edges b) :
    Operations.path (P.localOps op) (P.insidePath hx hy b h) = Operations.path op b := by
  induction b with
  | nil => rfl
  | cons b e ih =>
    exact congrArg (· ≫ op ⟨_, _, e⟩) (ih (P.edge _ h.2).1 h.1)

end Closed
end SHIGURE.Ariadne
