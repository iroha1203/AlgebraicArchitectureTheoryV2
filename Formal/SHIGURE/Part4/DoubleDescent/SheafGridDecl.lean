import Formal.SHIGURE.Part4.DoubleDescent.SheafGridDeclSquare
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionStage
import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveTransport

/-! # Declaration-first descent in the sheaf realization of Theorem 10.6

## Implementation notes

After reading the horizontal transition the two endpoint comparisons
are the ones in the simultaneous named reduct. This lets the cover of
declarations detect the equations on arbitrary coefficient transitions,
before any coefficient descent is used.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafCover
  SheafCover.Nerve SheafSupport SheafBridge WholeContext.Presentation
universe u v w t a b c d
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)

/-- The coefficient transition after the declaration step is the family
of original reducts, including the exchanges at both endpoints. -/
theorem decl_read (A : SheafCover.Nerve.Raw C (signature U)) :
    (grid C K).transpose.read (vertical C K) ((declSquare C K).move A) =
      (jointReduct C K).obj A := rfl

/-- Descent in the opposite order on the very same grid. -/
def declStage : (grid C K).transpose.Stage (vertical C K) (horizontal C K) (Whole S U)
    (Charts C (signature U)) (Overlaps C (signature U)) where
  p := source C (signature U)
  q := target C (signature U)
  test := valid C (signature U)
  base := SheafCover.Nerve.compare C (signature U)
  chart := declChart C K
  overlap := declOverlap C K
  square := declSquare C K
  detect A := by rw [decl_read]; exact valid_iff_jointReduct C K A
  transport e h i := SheafCover.Nerve.transport
    ((Transition.Family.atIndex (pieceSource C K) (pieceTarget C K) i).mapIso e) (h i)
  baseEquiv := compare_isEquivalence C (signature U)
  chartEquiv := declChart_equiv C K
  overlapFull := (declOverlap_fullyFaithful C K).1
  overlapFaithful := (declOverlap_fullyFaithful C K).2

end SHIGURE.SheafGrid
