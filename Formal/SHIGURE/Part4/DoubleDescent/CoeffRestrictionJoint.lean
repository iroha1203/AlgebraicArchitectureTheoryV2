import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionData
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveData

/-! # Joint restriction in the coefficient direction of Definition 10.4

## Implementation notes

Keep a dependent family of diagrams. This allows the sort names and
the underlying model category to vary between declaration pieces.
Each endpoint uses its own change on the actual overlap.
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

/-- A single change over all declaration pieces, retaining both projections. -/
def jointChange : Transition.Change (source F f) (target F f)
    (Functor.pi fun i => source (D i) f) (Functor.pi fun i => target (D i) f)
    (Functor.pi' fun i => (R i).onCharts U) (Functor.pi' fun i => (R i).onPairs f) :=
  ⟨NatIso.pi' fun i => ((R i).reduct f).src, NatIso.pi' fun i => ((R i).reduct f).tgt⟩

/-- Each component has its original transition and action on arrows. -/
theorem atIndex (i : I) :
    (jointChange R f).apply ⋙ Transition.Family.atIndex
      (fun i => source (D i) f) (fun i => target (D i) f) i =
    ((R i).reduct f).apply := rfl

/-- Joint faithfulness on coefficient fibers suffices to recover a map of
transition data before imposing the diagonal and triple equations. -/
theorem joint_faithful
    (H : ∀ Y : C, (Functor.pi' fun i => (R i).cut Y).Faithful) :
    (jointChange R f).apply.Faithful where
  map_injective := by
    intro A B g h e
    apply Transition.hom_ext
    funext a
    haveI := H (U a)
    apply (Functor.pi' fun i => (R i).cut (U a)).map_injective
    exact funext fun i => congrArg (fun k => k.app i a) e

end DiagramRestriction
end SHIGURE.CoeffPairs.Nerve
