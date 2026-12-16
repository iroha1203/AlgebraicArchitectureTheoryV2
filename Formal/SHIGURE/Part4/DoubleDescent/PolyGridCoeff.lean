import Formal.SHIGURE.Part4.DoubleDescent.PolyGridCoeffSquare
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisCover
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionStage

/-! # Coefficient-first descent for polynomial models in Theorem 10.6

## Implementation notes

Evaluate the declaration transition on each coefficient chart before
testing its unit and cocycle. The fppf cover then detects these equations
on the original bundles. On declaration intersections we only need to
recover maps between the two restrictions. Requiring effectiveness for
arbitrary raw transitions there would omit the necessary cocycle tests.
-/

noncomputable section
namespace SHIGURE.PolyGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected PolySupport PolyBridge WholeContext.Presentation
open CoeffPairs.Nerve (DiagramRestriction)
universe u v w t a b' c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

/-- On a chart of the given fppf cover, the square of Definition 10.4
recovers polynomial base change with both endpoint exchanges intact. -/
theorem coeff_read_atChart (A : (wholeContext r b S).Raw K) (a : C.I₀) :
    (atChart C r b K a).obj ((grid C r b K).read (horizontal C r b K)
      ((coeffSquare C r b K).move A)) = (baseChange r b K (C.f a)).move A := rfl

/-- Detection step of Theorem 10.6. The fppf test for the original
polynomial bundles applies even before imposing the declaration equations. -/
theorem coeff_detect (A : (wholeContext r b S).Raw K) :
    (wholeContext r b S).valid K A ↔
      vertical C r b K ((grid C r b K).read (horizontal C r b K)
        ((coeffSquare C r b K).move A)) := by
  refine (valid_iff_fppf r b K C A).trans (forall_congr' fun a => ?_)
  rw [coeff_read_atChart]

/-- Coefficient-first reconstruction in Theorem 10.6 for the total polynomial
fragment at fixed ranks and degree bounds. Fppf descent supplies the chart
equivalence and full faithfulness on declaration intersections. -/
def coeffStage : (grid C r b K).Stage (horizontal C r b K) (vertical C r b K)
    (Whole r b S U) ((wholeContext r b S).Charts K) ((wholeContext r b S).Overlaps K) where
  p := (wholeContext r b S).source K
  q := (wholeContext r b S).target K
  test := (wholeContext r b S).valid K
  base := (wholeContext r b S).compare K
  chart := coeffChart C r b K
  overlap := coeffOverlap C r b K
  square := coeffSquare C r b K
  detect := coeff_detect C r b K
  transport e h a := (wholeContext r b (C.X a)).transport K
    ((atChart C r b K a).mapIso e) (h a)
  baseEquiv := PolySupport.compare_equiv r b S K
  chartEquiv := coeffChart_equiv C r b K
  overlapFull := (coeffOverlap_fullyFaithful C r b K).1
  overlapFaithful := (coeffOverlap_fullyFaithful C r b K).2

end SHIGURE.PolyGrid
