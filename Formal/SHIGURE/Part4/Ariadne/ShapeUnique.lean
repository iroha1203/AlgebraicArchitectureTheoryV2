import Formal.SHIGURE.Part4.Ariadne.ShapeDiagram

/-! # Uniqueness of diagrams on the presented category in Proposition 11.5a -/

namespace SHIGURE.Ariadne.Shape
open CategoryTheory
universe u v w t s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {K : Cells.{u,v,s,r} V}

/-- Extensionality for `J K` in Proposition 11.5a. To recover a functor after
reading its generators, compare the vertex objects, the original edges and
both orientations of the comparison loops, transporting along the object equality. -/
theorem functor_ext {F G : J K ⥤ E} (h : F.obj = G.obj)
    (hmap : ∀ {x y : V} (e : Letter K x y),
      F.map ((project K).map (letter K e)) =
        eqToHom (congrFun h (vertex K x)) ≫ G.map ((project K).map (letter K e)) ≫
          eqToHom (congrFun h.symm (vertex K y))) :
    F = G := by
  refine CategoryTheory.Quotient.lift_unique' (Rel K) F G ?_
  have ho : (project K ⋙ F).obj = (project K ⋙ G).obj :=
    funext fun x => congrFun h ((project K).obj x)
  refine Paths.ext_functor ho ?_
  intro x y e
  exact hmap (x := x) (y := y) e

end SHIGURE.Ariadne.Shape
