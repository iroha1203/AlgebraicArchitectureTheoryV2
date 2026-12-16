import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainComparison

/-! # The flat exchange for tensor models with partial domains

## Implementation notes

Flat maps preserve inclusions of quasi-coherent domains. Lift the exchange
of the expanded presentations to the full subcategory on those domains.
This keeps the comparison of both projections of every coefficient overlap.
-/

noncomputable section
namespace SHIGURE.TensorAxis
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl TensorBridge DomainCover
universe u v w t a b c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  (K : DeclarationCover U)

variable (f : T ⟶ S) [Flat f] (h : V ≤ U)

/-- The actual exchange on the domain models of Definition 10.4. -/
def exchange : keep h S ⋙ pull (signature V) f ≅ pull (signature U) f ⋙ keep h T :=
  let n := TensorDomains.expandedNames (SheafBridge.inclusion h)
  let e := (TensorDomains.diagramCut n).exchange f
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (e.app A.obj)) (by
    intro A B m
    apply ObjectProperty.hom_ext
    exact e.hom.naturality m.hom)

/-- The comparison fixes every retained sort on the underlying expanded presentation. -/
theorem exchange_hom (A : Whole S U) (s : TensorDomains.Sorts (signature V)) :
    ((exchange f h).hom.app A).hom.hom.onSort s =
      𝟙 ((Scheme.Modules.pullback f).obj
        (A.obj.obj.carrier (TensorDomains.sortMap (SheafBridge.inclusion h) s))) := rfl

/-- The original carrier maps determine the entire arrow of tensor models. -/
theorem hom_ext {A B : Whole S U} {m n : A ⟶ B}
    (e : ∀ s, m.hom.hom.onSort (.inl s) = n.hom.hom.onSort (.inl s)) : m = n := by
  apply TensorDomains.read_injective
  apply TensorDomains.LinearArrow.ext
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  exact e

end SHIGURE.TensorAxis
