import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceNatural
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.Algebra.Category.Ring.Limits

/-! # Homogeneous and inhomogeneous sections in Proposition 13.7

## Implementation notes

Use the same fiber computation for both right hand sides. Gluing
coordinates in the given ring sheaf and testing the equations by
separatedness works without a chosen solution on the base.
-/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory Opposite Alternating
namespace Sections
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{t})

/-- Simultaneously consider the zero and prescribed right hand sides. -/
structure Datum where
  /-- One sequence of sections on each domain. -/
  seq (X : Cᵒᵖ) : ℕ → O.obj X
  /-- All restrictions are compatible with the operator's target. -/
  natural {X Y : Cᵒᵖ} (f : X ⟶ Y) (n : ℕ) : O.map f (seq X n) = seq Y n

/-- Take the kernel of the full product operator. -/
def zero : Datum O where
  seq _ := 0
  natural f _ := map_zero (O.map f).hom

/-- The prescribed right hand side of Proposition 13.7. -/
def prescribed : Datum O where
  seq X := input (O.obj X)
  natural f := map_input (O.map f).hom

variable {O} (a : Datum O)

/-- The entire fiber, without any choice of a base solution. -/
abbrev Fiber (X : Cᵒᵖ) := {c : ℕ → O.obj X // diff _ c = a.seq X}

/-- The difference operator commutes with restriction on every coordinate. -/
def cut {X Y : Cᵒᵖ} (f : X ⟶ Y) (c : Fiber a X) : Fiber a Y :=
  ⟨fun n => O.map f (c.val n),by
    funext n
    exact (map_diff (O.map f).hom c.val n).trans
      ((congrArg (O.map f) (congrFun c.property n)).trans (a.natural f n))⟩

/-- The fiber as a presheaf of actual sequences. -/
def sections : Cᵒᵖ ⥤ Type t where
  obj := Fiber a
  map f := ↾(cut a f)
  map_id X := by
    ext c n
    change O.map (𝟙 X) (c.val n) = _
    rw [O.map_id]
    rfl
  map_comp f g := by
    ext c n
    change O.map (f ≫ g) (c.val n) = _
    rw [O.map_comp]
    rfl

end Sections

end SHIGURE.Protocol
