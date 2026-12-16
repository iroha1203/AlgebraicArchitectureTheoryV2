import Formal.SHIGURE.Part4.DoubleDescent.TensorGridDeclSquare
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionStage

/-! # Declaration-first descent for tensor models in Theorem 10.6

## Implementation notes

Read the coefficient transition after declaration descent as the
simultaneous restriction to all pieces. This makes joint faithfulness
available on the diagonal and the triple fiber products. Testing only
transitions already induced by a global coefficient model would leave
the cocycle of the recovered maps unproved.
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorAxis TensorBridge WholeContext.Presentation
open DomainCover.Nerve (flat_fst flat_snd)
attribute [local instance] flat_fst flat_snd flat_member
universe u v w t a b c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

/-- The mixed square (10.1) uses the same two exchanges as the joint
restriction of arbitrary coefficient transitions to the declaration cover. -/
theorem decl_read (A : DomainCover.Nerve.Raw (signature U) C) :
    (grid C K).transpose.read (vertical C K) ((declSquare C K).move A) =
      (DomainCover.Nerve.jointChange C K).move A := rfl

/-- The declaration-first construction of Theorem 10.6 for partial
tensor models with their specified domain submodules. Declaration
descent recovers the overlap maps and the fppf cover gives effectivity. -/
def declStage : (grid C K).transpose.Stage (vertical C K) (horizontal C K)
    (Whole S U) (Charts C U) (Overlaps C U) where
  p := source C U
  q := target C U
  test := DomainCover.Nerve.coherent (signature U) C
  base := DomainCover.Nerve.compare (signature U) C
  chart := declChart C K
  overlap := declOverlap C K
  square := declSquare C K
  detect A := by
    rw [decl_read]
    exact DomainCover.Nerve.coherent_iff_pieces C K A
  transport e h i := DomainCover.Nerve.transport (signature (K.piece i)) C
    ((Transition.Family.atIndex (fun j => source C (K.piece j))
      (fun j => target C (K.piece j)) i).mapIso e) (h i)
  baseEquiv := DomainCover.Nerve.compare_equiv (signature U) C
  chartEquiv := declChart_equiv C K
  overlapFull := (declOverlap_fullyFaithful C K).1
  overlapFaithful := (declOverlap_fullyFaithful C K).2

end SHIGURE.TensorGrid
