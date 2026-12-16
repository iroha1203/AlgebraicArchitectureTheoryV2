import Formal.SHIGURE.Part4.DoubleDescent.PolyGridDeclSquare
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridCoeffChart
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionStage
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveTransport

/-! # Declaration-first descent for polynomial models in Theorem 10.6

## Implementation notes

Read the coefficient transition after declaration descent as the
simultaneous restriction to all pieces. This makes joint faithfulness
available on the diagonal and the triple fiber products. Testing only
transitions already induced by a global coefficient model would leave
the cocycle of the recovered maps unproved.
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

/-- The mixed square (10.1) uses the same two exchanges as the joint
restriction of arbitrary coefficient transitions to the declaration cover. -/
theorem decl_read (A : CoeffPairs.Nerve.Raw (diagram r b U) C.f) :
    (grid C r b K).transpose.read (vertical C r b K) ((declSquare C r b K).move A) =
      (DiagramRestriction.jointChange (PolyBridge.pieces r b K) C.f).move A := rfl

/-- The declaration-first construction of Theorem 10.6 for the total
polynomial fragment at the prescribed ranks and degrees. Declaration
descent recovers the overlap maps and the fppf cover gives effectivity. -/
def declStage : (grid C r b K).transpose.Stage (vertical C r b K) (horizontal C r b K)
    (Whole r b S U) (Charts C r b U) (Overlaps C r b U) where
  p := source C r b U
  q := target C r b U
  test := CoeffPairs.Nerve.valid (diagram r b U) C.f
  base := CoeffPairs.Nerve.compare (diagram r b U) C.f
  chart := declChart C r b K
  overlap := declOverlap C r b K
  square := declSquare C r b K
  detect A := by
    rw [decl_read]
    exact PolyBridge.coefficient_tests r b K C.f A
  transport e h i := CoeffPairs.Nerve.transport
    ((Transition.Family.atIndex (fun j => source C r b (K.piece j))
      (fun j => target C r b (K.piece j)) i).mapIso e) (h i)
  baseEquiv := piece_equiv C r b U
  chartEquiv := declChart_equiv C r b K
  overlapFull := (declOverlap_fullyFaithful C r b K).1
  overlapFaithful := (declOverlap_fullyFaithful C r b K).2

end SHIGURE.PolyGrid
