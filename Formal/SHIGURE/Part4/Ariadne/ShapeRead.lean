import Formal.SHIGURE.Part4.Ariadne.ShapeDiagram

/-! # Reading the original generators from a functor in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.Shape
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {K : Cells.{u,v,s,r} V} {x y z : V}

/-- The two signed letters form an actual isomorphism in the quotient. -/
def comparison (K : Cells V) (f : K.F) : vertex K (K.tgt f) ≅ vertex K (K.tgt f) where
  hom := (project K).map (letter K (.forward f))
  inv := (project K).map (letter K (.backward f))
  hom_inv_id := by
    rw [← (project K).map_comp, CategoryTheory.Quotient.sound (Rel K) (.forward_backward f)]
    exact (project K).map_id _
  inv_hom_id := by
    rw [← (project K).map_comp, CategoryTheory.Quotient.sound (Rel K) (.backward_forward f)]
    exact (project K).map_id _

/-- The edge generators of the presented category. -/
def edge (K : Cells V) : Operations (vertex K) := fun e => (project K).map (edges K e)

/-- Evaluation of a path after applying a functor. -/
theorem map_path {X : V → E} {D : Type i} [Category.{j} D] (F : E ⥤ D)
    (L : Operations X) (b : Path x y) :
    F.map (Operations.path L b) =
      Operations.path (X := fun z => F.obj (X z)) (fun e => F.map (L e)) b := by
  induction b with
  | nil => exact F.map_id _
  | cons b e ih =>
    rw [Operations.path_cons, Operations.path_cons, F.map_comp, ih]

/-- The face relation holds for the universal diagram itself. -/
theorem face (K : Cells V) (f : K.F) :
    Operations.path (edge K) (K.left f) ≫ (comparison K f).hom =
      Operations.path (edge K) (K.right f) := by
  have e := CategoryTheory.Quotient.sound (Rel K) (.face f)
  rw [(project K).map_comp, map_path, map_path] at e
  exact e

/-- The generators read from a functor satisfy every face Law. -/
def read (F : J K ⥤ E) : Diagram K (fun x => F.obj (vertex K x)) where
  op e := F.map (edge K e)
  cmp f := F.mapIso (comparison K f)
  law f := by
    have e := congrArg F.map (face K f)
    rw [F.map_comp, map_path, map_path] at e
    exact e

end SHIGURE.Ariadne.Shape
