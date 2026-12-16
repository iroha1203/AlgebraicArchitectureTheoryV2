import Formal.SHIGURE.Part4.DoubleDescent.TensorGridCoeffSquare
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionStage

/-! # Coefficient-first descent for tensor models in Theorem 10.6

## Implementation notes

Evaluate the declaration transition on every coefficient chart to
detect the unit and cocycle before declaration descent. On declaration
intersections we recover maps between the two prescribed restrictions
by full faithfulness. Arbitrary raw transitions on those intersections
need not satisfy the coefficient cocycle.
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorAxis TensorBridge WholeContext.Presentation
attribute [local instance] flat_member
universe u v
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

/-- At each fppf chart the square of Definition 10.4 recovers the
flat base change of the transition, including both endpoint exchanges. -/
theorem coeff_read_atChart (A : (retainedContext S P).Raw K) (a : C.I₀) :
    (atChart C K a).obj ((grid C K).read (horizontal C K)
      ((coeffSquare C K).move A)) = (TensorAxis.baseChange K (C.f a)).move A := rfl

/-- Theorem 10.6 detects the declaration equations of the descended
tensor maps on the original fppf cover. -/
theorem coeff_detect (A : (retainedContext S P).Raw K) :
    (retainedContext S P).valid K A ↔
      vertical C K ((grid C K).read (horizontal C K) ((coeffSquare C K).move A)) := by
  refine (TensorAxis.valid_iff_fppf K C A).trans (forall_congr' fun a => ?_)
  rw [coeff_read_atChart]

/-- Coefficient-first reconstruction in Theorem 10.6. Fppf descent
recovers the tensor models with domains and their comparison maps.
Declaration descent then glues the recovered pieces. -/
def coeffStage : (grid C K).Stage (horizontal C K) (vertical C K)
    (Whole S U) ((retainedContext S P).Charts K) ((retainedContext S P).Overlaps K) where
  p := (retainedContext S P).source K
  q := (retainedContext S P).target K
  test := (retainedContext S P).valid K
  base := (retainedContext S P).compare K
  chart := coeffChart C K
  overlap := coeffOverlap C K
  square := coeffSquare C K
  detect := coeff_detect C K
  transport e h a := (retainedContext (C.X a) P).transport K
    ((atChart C K a).mapIso e) (h a)
  baseEquiv := retained_equiv S K
  chartEquiv := coeffChart_equiv C K
  overlapFull := (coeffOverlap_fullyFaithful C K).1
  overlapFaithful := (coeffOverlap_fullyFaithful C K).2

end SHIGURE.TensorGrid
