import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsRead

/-!
# Preservation of the original tensor primitives in Setting 10.1

## Implementation notes

The inputs of a total operation, quantity or frame all come from the
original sorts. Naturality of the ordered tensor comparison transports
their preservation squares in both directions. Only this comparison
needs to be inverted, so the carrier maps can be arbitrary.
-/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u
variable {X : Scheme.{u}} {sig : Signature.{u}} {A B : Presentation X sig}
  (f : ∀ s : Sorts sig, A.obj.carrier s ⟶ B.obj.carrier s)

/-- The common input comparison for the three primitives also works
when the output is an auxiliary sort or the input list is empty. -/
private theorem reindex_iff (ss : List sig.SortType) (t : Sorts sig)
    (a : tensorModules A.obj.carrier (ss.map Sum.inl) ⟶ A.obj.carrier t)
    (b : tensorModules B.obj.carrier (ss.map Sum.inl) ⟶ B.obj.carrier t) :
    a ≫ f t = tensorModulesMap f (ss.map Sum.inl) ≫ b ↔
      ((tensorModulesReindexIso Sum.inl A.obj.carrier ss).hom ≫ a) ≫ f t =
        tensorModulesMap (fun s => f (Sum.inl s)) ss ≫
          (tensorModulesReindexIso Sum.inl B.obj.carrier ss).hom ≫ b := by
  rw [← Category.assoc (tensorModulesMap (fun s => f (Sum.inl s)) ss),
    tensorModulesReindexIso_naturality Sum.inl f ss, Category.assoc, Category.assoc]
  exact (cancel_epi (tensorModulesReindexIso Sum.inl A.obj.carrier ss).hom).symm

/-- API for `original`: total operation squares can be checked before
or after forgetting the auxiliary sorts. -/
theorem total_iff (t : sig.Total) :
    A.obj.total (Sum.inl t) ≫ f (Sum.inl (sig.totalArity t).output) =
      tensorModulesMap f ((sig.totalArity t).inputs.map Sum.inl) ≫ B.obj.total (Sum.inl t) ↔
    (original A).obj.total t ≫ f (Sum.inl (sig.totalArity t).output) =
      tensorModulesMap (fun s => f (Sum.inl s)) (sig.totalArity t).inputs ≫
        (original B).obj.total t :=
  reindex_iff (A := A) (B := B) f (sig.totalArity t).inputs (Sum.inl (sig.totalArity t).output)
    (A.obj.total (Sum.inl t)) (B.obj.total (Sum.inl t))

/-- API for `original`: the same test applies to all quantity symbols. -/
theorem quantity_iff (q : sig.Quantity) :
    A.obj.quantity q ≫ f (Sum.inl (sig.quantityArity q).output) =
      tensorModulesMap f ((sig.quantityArity q).inputs.map Sum.inl) ≫ B.obj.quantity q ↔
    (original A).obj.quantity q ≫ f (Sum.inl (sig.quantityArity q).output) =
      tensorModulesMap (fun s => f (Sum.inl s)) (sig.quantityArity q).inputs ≫
        (original B).obj.quantity q :=
  reindex_iff (A := A) (B := B) f (sig.quantityArity q).inputs
    (Sum.inl (sig.quantityArity q).output) (A.obj.quantity q) (B.obj.quantity q)

/-- API for `frame`: the comparison symbol must intertwine the ambient
map with the tensor of the maps at the original input sorts. -/
theorem frame_iff (d : Slot sig) :
    A.obj.total (Sum.inr (Sum.inl d)) ≫ f (Sum.inr (Sum.inl d)) =
      tensorModulesMap f ((inputs sig d).map Sum.inl) ≫ B.obj.total (Sum.inr (Sum.inl d)) ↔
    frame A d ≫ f (Sum.inr (Sum.inl d)) =
      tensorModulesMap (fun s => f (Sum.inl s)) (inputs sig d) ≫ frame B d :=
  reindex_iff (A := A) (B := B) f (inputs sig d) (Sum.inr (Sum.inl d))
    (A.obj.total (Sum.inr (Sum.inl d))) (B.obj.total (Sum.inr (Sum.inl d)))

/-- Read the underlying arrow for `LinearArrow.base` in Setting 10.1
by restricting the carrier maps of a presentation morphism. -/
def originalMap (m : A ⟶ B) : original A ⟶ original B :=
  ObjectProperty.homMk
    { onSort := fun s => m.hom.onSort (Sum.inl s)
      preservesTotal := fun t => (total_iff (A := A) (B := B) m.hom.onSort t).mp
        (m.hom.preservesTotal (Sum.inl t))
      preservesQuantity := fun q => (quantity_iff (A := A) (B := B) m.hom.onSort q).mp
        (m.hom.preservesQuantity q) }

/-- Compute each component of `originalMap` at the corresponding sort
of the expanded signature. -/
theorem originalMap_onSort (m : A ⟶ B) (s : sig.SortType) :
    (originalMap m).hom.onSort s = m.hom.onSort (Sum.inl s) := rfl

end SHIGURE.TensorDomains
