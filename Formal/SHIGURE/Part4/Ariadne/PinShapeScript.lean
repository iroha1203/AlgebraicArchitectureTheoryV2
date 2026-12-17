import Formal.SHIGURE.Part4.Ariadne.PinShapeFaces

/-! # Retaining the original three-cells in Proposition 11.10 -/

namespace SHIGURE.Ariadne
open Quiver
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V] {W : Type w} [Quiver.{t} W]

namespace Substitute
variable (m : Substitute V W) (K : Cells.{u,v,r,s} V) (E : Faces.{w,t,i} W)
variable {x y z : V} {a b : Path x y}

/-- A composable sequence of substituted rewrites. -/
def script : ∀ {b : Path x y}, Script K.toFaces a b →
    Script (m.faces K E) (m.path a) (m.path b)
  | _, @Path.nil _ .(K.toFaces.steps x y) _ =>
    @Path.nil _ ((m.faces K E).steps _ _) _
  | _, @Path.cons _ .(K.toFaces.steps x y) _ _ _ l e =>
    @Path.cons _ ((m.faces K E).steps _ _) _ _ _ (script l) (m.step K E e)

/-- Proposition 11.10. Keep every old three-cell and add no new
ones. The two contexts in each step are substituted independently. -/
def cells : Cells W where
  toFaces := m.faces K E
  G := K.G
  start := m.vertex ∘ K.start
  finish := m.vertex ∘ K.finish
  initial g := m.path (K.initial g)
  final g := m.path (K.final g)
  upper g := m.script K E (K.upper g)
  lower g := m.script K E (K.lower g)

/-- No rewrite is inserted or contracted by path substitution. -/
theorem script_length (l : Script K.toFaces a b) :
    letI := K.toFaces.steps x y
    letI := (m.faces K E).steps (m.vertex x) (m.vertex y)
    (m.script K E l).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

end Substitute
end SHIGURE.Ariadne
