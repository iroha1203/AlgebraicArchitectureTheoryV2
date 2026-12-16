import Formal.SHIGURE.Part4.Ariadne.RigidEdge
import Formal.SHIGURE.Part4.Ariadne.ShapeRecovery

/-! # Strict diagram completions on specified objects in Proposition 11.5a

## Implementation notes

Work in the fibre of the object assignment, using the generator
presentation of functors proved in `Shape.diagramEquiv`. The specified
comparisons are actual isomorphisms. Edge conditions are tested on
the diagram without a choice of lifts. Morphisms below will be
natural isomorphisms between the extended functors.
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


/-- A diagram with the required core and comparisons, prior to fixing any edges. -/
structure CoreDiagram (H : Frame K R) where
  /-- Specifying the functor on generators with exactly the prescribed objects. -/
  data : Shape.Diagram K X
  /-- The given comparison isomorphisms. -/
  compare : ∀ f, data.cmp f = (H.compare f).val
  /-- Strong operations having the prescribed projected values. -/
  admissible : ∀ e, R.Admissible e (data.op e)

/-- The represented functor on all arrows of the presented category. -/
def CoreDiagram.diagram (A : CoreDiagram H) : Shape.J K ⥤ E := A.data.extend

/-- The represented diagram really uses the given comparisons. -/
theorem CoreDiagram.diagram_comparison (A : CoreDiagram H) (f : K.F) :
    A.diagram.mapIso (Shape.comparison K f) = (H.compare f).val :=
  (A.data.extend_comparison f).trans (A.compare f)

/-- Read an actual operation as the image of the corresponding generating edge. -/
theorem CoreDiagram.diagram_edge (A : CoreDiagram H) (e : Edge V) :
    A.diagram.map (Shape.edge K e) = A.data.op e := A.data.extend_edge e

/-- The strict completion requires equality on the fixed and forbidden edges. -/
structure Rigid (H : Frame K R) (L : Layout K) (S : Set L.Candidate) extends CoreDiagram H where
  /-- On the fixed subpresentation all edge operations are fixed. -/
  fixed : ∀ e ∈ L.P.edges, data.op e = R.base e
  /-- Forbidden candidates also retain their original operations. -/
  forbidden : ∀ e : L.Candidate, e ∉ S → data.op e.val = R.base e.val

/-- The actual isomorphisms between diagrams, subject to the kernel
and fixed vertex conditions. -/
structure RigidIso (A B : Rigid H L S) where
  /-- An isomorphism of functors, including all naturality conditions. -/
  iso : A.diagram ≅ B.diagram
  /-- Its vertex components lie over identities. -/
  vertical : ∀ x, p.map (iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))
  /-- The fixed identification is strict. -/
  fixed : ∀ x ∈ L.P.vertices, iso.hom.app (Shape.vertex K x) = 𝟙 (X x)

end SHIGURE.Ariadne
