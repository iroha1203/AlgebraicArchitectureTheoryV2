import Formal.SHIGURE.Part4.DoubleDescent.SheafGridCoeffSquare
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisCover
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionStage

/-! # Coefficient-first descent for relative sheaves in Theorem 10.6

## Implementation notes

Read the declaration transition on each open before imposing the
declaration equations. This allows detection by the open cover on
arbitrary raw transitions. On intersections only descent of maps is
used, avoiding an effectiveness assumption for untested transitions.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafCover
  SheafCover.Nerve SheafSupport SheafBridge WholeContext.Presentation
universe u v w t a b c d
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)

/-- Reading the coefficient comparison of Definition 10.4 on one open
recovers the whole base change, including both endpoint identifications. -/
theorem coeff_read_atOpen (A : (presentation S P).Raw K) (a : C.I₀) :
    (atOpen C K a).obj ((grid C K).read (horizontal C K) ((coeffSquare C K).move A)) =
      (baseChange K (C.f a)).move A := rfl

/-- Detection of the remaining declaration equations in the coefficient-first order. -/
theorem coeff_detect (A : (presentation S P).Raw K) :
    (presentation S P).valid K A ↔
      vertical C K ((grid C K).read (horizontal C K) ((coeffSquare C K).move A)) := by
  refine (valid_iff_openCover K C A).trans (forall_congr' fun a => ?_)
  rw [coeff_read_atOpen]

/-- The coefficient-first stage of Theorem 10.6 uses the original sheaf
comparison on charts and reconstructs all maps on declaration intersections. -/
def coeffStage : (grid C K).Stage (horizontal C K) (vertical C K) (Whole S U)
    ((presentation S P).Charts K) ((presentation S P).Overlaps K) where
  p := (presentation S P).source K
  q := (presentation S P).target K
  test := (presentation S P).valid K
  base := (presentation S P).compare K
  chart := coeffChart C K
  overlap := overlapComparison C (fun z => signature (intersection K z))
  square := coeffSquare C K
  detect := coeff_detect C K
  transport e h a := (presentation (C.X a) P).transport K ((atOpen C K a).mapIso e) (h a)
  baseEquiv := SheafSupport.compare_equiv S K
  chartEquiv := SheafCover.Nerve.chart_equiv C (fun i => signature (K.piece i))
  overlapFull := (overlap_fullyFaithful C (fun z => signature (intersection K z))).1
  overlapFaithful := (overlap_fullyFaithful C (fun z => signature (intersection K z))).2

end SHIGURE.SheafGrid
