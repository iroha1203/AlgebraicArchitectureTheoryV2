import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsFamily
import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisReassembly
import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisEmpty

/-! # The local categories of the finite induction in Theorem 10.6

## Implementation notes

I is the type of directions still under consideration. The chart
category holds the family on the product of their index types.
Store the same restrictions used for the one-direction equations
and for each mixed face. After removing a direction the new chart
category can differ from the original one.
-/

noncomputable section
namespace SHIGURE.Transition.FiniteOrder
open CategoryTheory Residual
universe w u v a b k
variable {I : Type w}

/-- Restrictions, diagonal and triple tests and exchanges for one set of directions. -/
structure Diagram (I : Type w) where
  /-- Simultaneous chart families. -/
  charts : Cat.{v,u}
  /-- Families on each type of overlap. -/
  overlap : I → Cat.{v,u}
  /-- First projection in each direction. -/
  src : ∀ i, charts ⥤ overlap i
  /-- Second projection in each direction. -/
  tgt : ∀ i, charts ⥤ overlap i
  /-- Diagonal restrictions. -/
  diagonal : I → Cat.{v,u}
  /-- Triple restrictions. -/
  triple : I → Cat.{v,u}
  /-- The projections and endpoint comparisons for each unit and triple. -/
  equations : ∀ i, Tests (src i) (tgt i) (diagonal i) (triple i)
  /-- The simultaneous overlaps of two distinct directions. -/
  common : ∀ i j : I, i ≠ j → Cat.{v,u}
  /-- The exchange comparisons between two distinct directions. -/
  face : ∀ i j ne, Face (src i) (tgt i) (src j) (tgt j) (common i j ne)

namespace Diagram
variable (X : Diagram.{w,u,v} I)

/-- All local objects and all compatible arrows in the given directions. -/
abbrev Local := (valid (fun i => (X.equations i).valid) X.face).FullSubcategory

/-- The family of original local objects. -/
def chartsOf : X.Local ⥤ X.charts :=
  (valid (fun i => (X.equations i).valid) X.face).ι ⋙ forget _ _

/-- An arrow is determined by its local components. -/
instance chartsOfFaithful : X.chartsOf.Faithful := by
  unfold chartsOf
  infer_instance

/-- Both orientations of each face through the chosen direction. -/
abbrev through (i : I) (j : Rest i) := incident X.face i j

end Diagram
end SHIGURE.Transition.FiniteOrder
