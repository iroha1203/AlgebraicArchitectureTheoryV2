import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderData

/-! # Single-direction inputs in the induction of Theorem 10.6

## Implementation notes

Use the comparison on charts with its full one-direction tests.
On each remaining overlap use only full faithfulness into the
transition category. The comparisons involving two remaining axes
are required to be the same as those on each single axis. No
comparison of global reconstructions is part of these inputs.
-/

noncomputable section
namespace SHIGURE.Transition.FiniteOrder
open CategoryTheory Residual
universe w u v a b k
variable {I : Type w}

/-- Single-direction restrictions and their unit, composition and exchange comparisons. -/
structure Step (X : Diagram.{w,u,v} I) (i : I) (Y : Diagram.{w,u,v} (Rest i)) where
  /-- Restrict along the selected direction on all remaining charts. -/
  F : Y.charts ⥤ (X.equations i).valid.FullSubcategory
  /-- Restrict on every remaining overlap. -/
  G : ∀ j, Y.overlap j ⥤ Data (X.through i j).p' (X.through i j).q'
  /-- The squares at the two projections of each remaining direction. -/
  L : ∀ j, Change (Y.src j) (Y.tgt j)
    ((X.equations i).valid.ι ⋙ (X.through i j).left.apply)
    ((X.equations i).valid.ι ⋙ (X.through i j).right.apply) F (G j)
  /-- Restriction at each diagonal. -/
  D : ∀ j, Y.diagonal j ⥤ X.diagonal j.val
  /-- Restriction on triples in one direction. -/
  T : ∀ j, Y.triple j ⥤ X.triple j.val
  /-- Restriction on common refinements in two directions. -/
  H : ∀ j l ne, Y.common j l ne ⥤ X.common j.val l.val (fun e => ne (Subtype.ext e))
  /-- Compatibility with the unit and the composition comparisons. -/
  single : ∀ j, Tests.Exchange ((X.through i j).grid.underlyingChange (L j))
    (Y.equations j) (X.equations j.val) (D j) (T j)
  /-- The two orders of exchanging all three restrictions. -/
  pair : ∀ j l ne, Cube (Y.face j l ne).grid (away X.face i j l ne).grid
    (F ⋙ (X.equations i).valid.ι ⋙ forget _ _) (G j ⋙ forget _ _) (G l ⋙ forget _ _) (H j l ne)
  /-- Use the fixed change for the first remaining direction. -/
  top : ∀ j l ne, (pair j l ne).top = (X.through i j).grid.underlyingChange (L j)
  /-- Use the fixed change for the second remaining direction. -/
  side : ∀ j l ne, (pair j l ne).side = (X.through i l).grid.underlyingChange (L l)

namespace Step
variable {X : Diagram.{w,u,v} I} {i : I} {Y : Diagram.{w,u,v} (Rest i)} (S : Step X i Y)

/-- Single-direction conclusions of Theorem 10.3 at the required restrictions. -/
structure Effective : Prop where
  /-- Recover objects and maps on charts. -/
  charts : S.F.IsEquivalence
  /-- Recover all maps on the overlaps. -/
  overlaps : ∀ j, (S.G j).Full ∧ (S.G j).Faithful
  /-- Detect equalities on diagonals. -/
  diagonals : ∀ j, (S.D j).Faithful
  /-- Detect equalities on triples. -/
  triples : ∀ j, (S.T j).Faithful
  /-- Detect equalities on common refinements. -/
  common : ∀ j l ne, (S.H j l ne).Faithful

end Step
end SHIGURE.Transition.FiniteOrder
