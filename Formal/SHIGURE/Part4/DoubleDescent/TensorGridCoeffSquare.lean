import Formal.SHIGURE.Part4.DoubleDescent.TensorGridCoeffChart

/-! # The coefficient square for tensor models in Definition 10.4

## Implementation notes

At either endpoint of a declaration transition, use the exchange of
flat pullback with restriction to the intersection. The comparison
in coefficient transitions supplies the square over both projections
of each fiber product. Comparing the carriers alone would forget
the prescribed domain embeddings and the values on these domains.
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorAxis TensorBridge WholeContext.Presentation
attribute [local instance] flat_member
universe u v
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

/-- For (10.1), compare the two restrictions at the chosen endpoint
using its inclusion of the common declaration context. -/
private def coeffFace (j : K.Index × K.Index → K.Index)
    (h : ∀ z, intersection K z ≤ K.piece (j z)) :
    coeffChart C K ⋙ (horizontal C K).ι ⋙ (corner C K j h).apply ≅
      (Functor.pi' fun z => Pi.eval (fun i => Whole S (K.piece i)) (j z) ⋙
        keep (h z) S) ⋙ coeffOverlap C K := by
  refine NatIso.ofComponents (fun A => Transition.isoMk
    (Pi.isoMk fun z => Pi.isoMk fun a =>
      ((TensorAxis.exchange (C.f a) (h z)).app (A (j z))).symm) ?_) ?_
  · funext z ab
    exact congrFun (((DomainCover.Nerve.compareReductIso C (h z)).inv.app (A (j z))).comm) ab
  · intro A B g
    apply Transition.hom_ext
    funext z a
    exact (TensorAxis.exchange (C.f a) (h z)).inv.naturality (g (j z))

/-- The mixed square of Definition 10.4 for partial tensor models.
The declaration transition runs from the second piece to the first. -/
def coeffSquare : Transition.Change
    ((retainedContext S P).source K) ((retainedContext S P).target K)
    ((horizontal C K).ι ⋙ (grid C K).left.apply)
    ((horizontal C K).ι ⋙ (grid C K).right.apply)
    (coeffChart C K) (coeffOverlap C K) :=
  ⟨coeffFace C K Prod.snd fun _ => (Inclusion.Native.meets P).right _ _,
    coeffFace C K Prod.fst fun _ => (Inclusion.Native.meets P).left _ _⟩

end SHIGURE.TensorGrid
