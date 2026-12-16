import Formal.SHIGURE.Part4.DoubleDescent.TensorGridCoeff
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridDecl
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionOrders

/-! # Matching the two restrictions in the tensor case of Theorem 10.6

## Implementation notes

Both restrictions act on the canonically isomorphic local structures and corresponding maps. For their
transitions use the two comparison squares, one in the category of
coefficient transitions and one on the declaration data at each coefficient chart.
This only compares restrictions of a given global model and therefore
does not assume that the two reconstructions agree.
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

/-- Both orders restrict to the isomorphic partial models and corresponding linear maps at each cell. -/
def cellsIso :
    (coeffStage C K).restrict ⋙ (grid C K).localFamily (horizontal C K) (vertical C K) ≅
      Transition.Grid.other (declStage C K) ⋙
        (grid C K).localFamily (horizontal C K) (vertical C K) :=
  NatIso.ofComponents (fun A => Pi.isoMk fun i => Pi.isoMk fun a =>
    (TensorAxis.exchange (C.f a) (K.subset i)).app A)
    (by
      intro A B g
      funext i a
      exact (TensorAxis.exchange (C.f a) (K.subset i)).hom.naturality g)

end SHIGURE.TensorGrid
