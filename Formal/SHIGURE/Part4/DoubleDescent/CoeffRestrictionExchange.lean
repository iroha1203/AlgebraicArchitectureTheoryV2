import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionGlobal
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionJoint
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveComparison

/-! # The joint exchange for global coefficient objects in Theorem 10.6

## Implementation notes

Bundle the chartwise comparisons in the category of transitions.
This keeps the overlap squares and makes the underlying change on
each cell available for comparing the two descent orders.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b w
variable {C : Type u} [Category.{v} C]
  {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}

namespace DiagramRestriction
variable [HasPullbacks C] {I : Type w} {D : I → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  (R : ∀ i, DiagramRestriction F (D i)) {X : C} {ι : Type t} {U : ι → C} (f : ∀ i, U i ⟶ X)

/-- Both restriction orders for global objects agree on every overlap in (10.1). -/
def jointExchange :
    (Functor.pi' fun i => (R i).cut X) ⋙
      Transition.Family.overlap (fun i => source (D i) f) (fun i => target (D i) f)
        (fun i => compare (D i) f ⋙ (valid (D i) f).ι) ≅
    compare F f ⋙ (valid F f).ι ⋙ (jointChange R f).apply :=
  Functor.isoWhiskerRight
    (NatIso.pi'
      (F := Functor.pi' fun i => (R i).cut X ⋙ compare (D i) f ⋙ (valid (D i) f).ι)
      (G := Functor.pi' fun i => compare F f ⋙ (valid F f).ι ⋙ ((R i).reduct f).apply)
      (fun i => (R i).compareReductIso f))
    (Transition.Family.bundle (fun i => source (D i) f) (fun i => target (D i) f))

/-- The local identification of Theorem 10.6 is the specified exchange on each cell. -/
theorem jointExchange_hom (A : F.obj (.mk (op X))) (i : I) (a : ι) :
    ((jointExchange R f).hom.app A).app i a = ((R i).exchange (f a)).hom.app A := rfl

end DiagramRestriction
end SHIGURE.CoeffPairs.Nerve
