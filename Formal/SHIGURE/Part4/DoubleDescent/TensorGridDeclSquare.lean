import Formal.SHIGURE.Part4.DoubleDescent.TensorGridDeclChart
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridDeclOverlap
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisExchange

/-! # Exchange at the two flat projections in Theorem 10.6

## Implementation notes

Pull back a whole declaration transition along each projection before
regrouping the overlaps. A comparison of the tensor models in each
cell alone would omit compatibility with the declaration transitions
in (10.1). The inverse of the base comparison gives the direction
needed by the transposed grid.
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

/-- The source face of the declaration comparison, with its overlap identification. -/
private def declSrc :
    declChart C K ⋙ (vertical C K).ι ⋙ (grid C K).transpose.left.apply ≅
      source C U ⋙ declOverlap C K := by
  refine NatIso.ofComponents (fun A => Transition.isoMk
    (Pi.isoMk fun i => Pi.isoMk fun ab =>
      (TensorAxis.exchange (pullback.fst (C.f ab.1) (C.f ab.2)) (K.subset i)).app (A ab.1)) ?_) ?_
  · funext z ab
    exact congrFun (((TensorAxis.baseCompareIso K
      (pullback.fst (C.f ab.1) (C.f ab.2))).inv.app (A ab.1)).comm) z
  · intro A B g
    apply Transition.hom_ext
    funext i ab
    exact (TensorAxis.exchange (pullback.fst (C.f ab.1) (C.f ab.2)) (K.subset i)).hom.naturality
      (g ab.1)

/-- The target face of the declaration comparison, with its overlap identification. -/
private def declTgt :
    declChart C K ⋙ (vertical C K).ι ⋙ (grid C K).transpose.right.apply ≅
      target C U ⋙ declOverlap C K := by
  refine NatIso.ofComponents (fun A => Transition.isoMk
    (Pi.isoMk fun i => Pi.isoMk fun ab =>
      (TensorAxis.exchange (pullback.snd (C.f ab.1) (C.f ab.2)) (K.subset i)).app (A ab.2)) ?_) ?_
  · funext z ab
    exact congrFun (((TensorAxis.baseCompareIso K
      (pullback.snd (C.f ab.1) (C.f ab.2))).inv.app (A ab.2)).comm) z
  · intro A B g
    apply Transition.hom_ext
    funext i ab
    exact (TensorAxis.exchange (pullback.snd (C.f ab.1) (C.f ab.2)) (K.subset i)).hom.naturality
      (g ab.2)

/-- For the declaration step of Theorem 10.6, insert the standard
comparisons of (10.1) for both projections of each fppf overlap. -/
def declSquare : Transition.Change (source C U) (target C U)
    ((vertical C K).ι ⋙ (grid C K).transpose.left.apply)
    ((vertical C K).ι ⋙ (grid C K).transpose.right.apply)
    (declChart C K) (declOverlap C K) :=
  ⟨declSrc C K, declTgt C K⟩

end SHIGURE.TensorGrid
