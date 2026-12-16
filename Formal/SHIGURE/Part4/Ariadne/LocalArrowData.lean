import Formal.SHIGURE.Part4.Ariadne.LocalRepairComposition
import Formal.SHIGURE.Part4.Ariadne.RepairSquare

/-! # Comparing actual local operations in Theorem 11.6

## Implementation notes

The retained vertices are the entire domain of the comparison.
In particular an isolated vertex still has a component, whereas
the reference padding of omitted edges imposes no extra square.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W : Closed K} {H : Frame K R} {L : Layout K}

/-- The source vertex in a closed piece. -/
abbrev Closed.src (U : Closed K) (e : U.edges) : U.vertices :=
  ⟨e.val.1, (U.edge e.val e.property).1⟩

/-- The target vertex in the same closed piece. -/
abbrev Closed.dst (U : Closed K) (e : U.edges) : U.vertices :=
  ⟨e.val.2.1, (U.edge e.val e.property).2⟩

/-- A local reidentification of actual repairs at full permission. -/
structure LocalReident (A B : LocalRepair H P U) where
  /-- The chosen vertical automorphisms. -/
  app : ∀ x : U.vertices, Vertical p (X x.val)
  /-- Triviality is tested only at the retained fixed vertices. -/
  fixed : ∀ x : U.vertices, x.val ∈ P.vertices → app x = 1
  /-- The actual operations intertwine on each edge of the piece. -/
  square : ∀ e : U.edges, A.op e.val ≫ arrow (app (U.dst e)) =
    arrow (app (U.src e)) ≫ B.op e.val

/-- The same comparison in cochain coordinates, retaining all translations. -/
structure LocalTranslation (a b : LocalSolution H P U) where
  /-- Translation parameter at each vertex, vanishing on the fixed part. -/
  value : LocalKernel.C0 P U R
  /-- The effect on the edge correction. -/
  target : b.h = a.h + LocalKernel.d0 P U R value

end SHIGURE.Ariadne
