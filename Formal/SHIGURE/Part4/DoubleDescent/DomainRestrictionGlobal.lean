import Formal.SHIGURE.Part4.DoubleDescent.DomainRestrictionData

/-! # Comparing the two tensor restrictions on the coefficient transitions

## Implementation notes

On the geometric overlaps retain the domain conditions on both ends.
Use the square in the ambient tensor category and faithfulness of the
full inclusion on each pair. This avoids any choice of a lift of the
individual domain maps.
-/

noncomputable section
namespace SHIGURE.DomainCover.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorBridge TensorAxis
universe u v w t a b c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} (h : V ≤ U)
attribute [local instance] flat_fst flat_snd flat_member

/-- The mixed square of Definition 10.4 is the one for the expanded
symbols, tested on the two flat projections of every pair. -/
def compareReductIso :
    keep h S ⋙ compare (signature V) C ⋙ (coherent (signature V) C).ι ≅
      compare (signature U) C ⋙ (coherent (signature U) C).ι ⋙ (reduct C h).apply := by
  refine NatIso.ofComponents (fun A => Transition.isoMk
    (Pi.isoMk fun i => (TensorAxis.exchange (C.f i) h).app A) ?_) ?_
  · funext z
    apply ObjectProperty.hom_ext
    let R := TensorDomains.diagramCut (TensorDomains.expandedNames (SheafBridge.inclusion h))
    exact congrFun ((R.compareReductIso C.f).hom.app A.obj).comm z
  · intro A B m
    apply Transition.hom_ext
    funext i
    exact (TensorAxis.exchange (C.f i) h).hom.naturality m

/-- The component on each chart is the prescribed exchange of partial models. -/
theorem compareReductIso_hom (A : Whole S U) (a : C.I₀) :
    ((compareReductIso C h).hom.app A).app a =
      (TensorAxis.exchange (C.f a) h).hom.app A := rfl

end SHIGURE.DomainCover.Nerve
