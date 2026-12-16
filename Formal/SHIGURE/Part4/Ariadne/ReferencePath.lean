import Formal.SHIGURE.Part4.Ariadne.CellDiagramData
import Formal.SHIGURE.Part4.Ariadne.StrongLiftPath
import Mathlib.CategoryTheory.PathCategory.Basic

/-! # Actual paths of operations in Setting 11.1

## Implementation notes

Keep one operation for every named edge. Interpret paths through the
free category of the quiver, so that paths still distinguish the two
sides of a face before imposing any compatibility equation.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

/-- A family of actual operations on the given objects. -/
abbrev Operations (X : V → E) := ∀ e : Edge V, X e.1 ⟶ X e.2.1

namespace Operations
variable (L : Operations X)

/-- Realize the names as a prefunctor on the underlying quiver. -/
def assignments : V ⥤q E where
  obj := X
  map {x y} e := L ⟨x, y, e⟩

/-- The composite of actual operations along a path in travel order. -/
def path (a : Path x y) : X x ⟶ X y := (Paths.lift (assignments L)).map a

/-- The empty path gives the identity. -/
theorem path_nil (x : V) : path L (.nil : Path x x) = 𝟙 _ := rfl

/-- Append one named edge on the right. -/
theorem path_cons (a : Path x y) (e : y ⟶ z) :
    path L (a.cons e) = path L a ≫ L ⟨y, z, e⟩ := rfl

/-- A singleton path recovers the original operation. -/
theorem path_edge (e : x ⟶ y) : path L e.toPath = L ⟨x, y, e⟩ :=
  Paths.lift_toPath (assignments L) e

/-- Concatenation agrees with actual composition. -/
theorem path_comp (a : Path x y) (b : Path y z) :
    path L (a.comp b) = path L a ≫ path L b :=
  (Paths.lift (assignments L)).map_comp a b

/-- Any composite of strong edges is strong, including the empty path. -/
theorem path_strong (h : ∀ e, Strong p (L e)) (a : Path x y) : Strong p (path L a) := by
  induction a with
  | nil => exact Strong.iso p (Iso.refl _)
  | cons _ e ih => exact Strong.comp ih (h ⟨_, _, e⟩)

/-- Projected composites are also strong under the second hypothesis
of Setting 11.1. -/
theorem projected_strong (h : ∀ e, Strong q (p.map (L e))) (a : Path x y) :
    Strong q (p.map (path L a)) := by
  induction a with
  | nil => rw [path_nil, p.map_id]; exact Strong.iso q (Iso.refl _)
  | cons a e ih => rw [path_cons, p.map_comp]; exact Strong.comp ih (h ⟨_, _, e⟩)

end Operations
end SHIGURE.Ariadne
