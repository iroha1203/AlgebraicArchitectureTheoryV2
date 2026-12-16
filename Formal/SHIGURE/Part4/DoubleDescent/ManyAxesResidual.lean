import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesData

/-! # Equations on the unprocessed directions of Theorem 10.6

## Implementation notes

Use only off-diagonal pairs for the remaining mixed tests. The
single-axis equations include their own diagonal tests, which for a
flat cover need not be identities on the entire self-overlap.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe w u v a b c d e f g h l m
namespace Residual
variable {C : Type u} [Category.{v} C]
  {I : Type w} {E : I → Type c} [∀ i, Category.{d} (E i)]
  (r s : ∀ i, C ⥤ E i)

/-- The remaining transitions on the same family of objects. -/
abbrev Raw := Data (Functor.pi' r) (Functor.pi' s)

/-- Retain just one of the remaining transitions and its square. -/
def component (i : I) : Raw r s ⥤ Data (r i) (s i) where
  obj X := ⟨X.obj, Pi.isoApp X.iso i⟩
  map f := ⟨f.app, congrFun f.comm i⟩

variable {r s}
  {J : ∀ i j : I, i ≠ j → Type g}
  [∀ i j ne, Category.{h} (J i j ne)]
  (V : ∀ i, ObjectProperty (Data (r i) (s i)))
  (W : ∀ i j (h : i ≠ j), Face (r i) (s i) (r j) (s j) (J i j h))

/-- All the remaining one-direction equations and all residual mixed squares. -/
def valid : ObjectProperty (Raw r s) := fun X =>
  (∀ i, V i ((component r s i).obj X)) ∧ ∀ i j h,
    (W i j h).grid.Mixed (Pi.isoApp X.iso i) (Pi.isoApp X.iso j)

end Residual
end SHIGURE.Transition
