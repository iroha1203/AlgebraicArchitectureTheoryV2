import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverValid

/-!
# Pullback of the unary primitives of Setting 10.1

## Implementation notes

The inclusion and the partial operation use the same singleton input
tensor. Its right unit and the finite tensor comparison give a common
source isomorphism for both maps. Using the identity on the underlying
module would require a separate coherence proof for the right unit.
The equations hold on presentations for every scheme morphism. Flatness
enters when interpreting the pulled-back embedding as a submodule.
-/

noncomputable section
namespace SHIGURE.DomainCover
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
universe u
variable {X Y : Scheme.{u}} {sig : Signature.{u}} (f : Y ⟶ X) (A : Presentation X sig)

/-- Compare the pullback of a domain with the source read from the
unary primitives of the pulled-back presentation in Setting 10.1. -/
def domainIso (d : Slot sig) :
    (Scheme.Modules.pullback f).obj (domain A d) ≅ domain (schemeStructurePullback f A) d :=
  (Scheme.Modules.pullback f).mapIso (tensorModuleRightUnit (domain A d)).symm ≪≫
    tensorModulesPullbackIso f A.obj.carrier A.property [Sum.inr (Sum.inr d)] ≪≫
    tensorModuleRightUnit (domain (schemeStructurePullback f A) d)

/-- For any unary map on the given domain, the two tensor comparisons
cancel against the ones used in `domainIso`. -/
private theorem domainIso_unary (d : Slot sig) {N : X.Modules}
    (a : tensorModule (domain A d) (unitModule X) ⟶ N) :
    (domainIso f A d).hom ≫
        (tensorModuleRightUnit (domain (schemeStructurePullback f A) d)).inv ≫
        (tensorModulesPullbackIso f A.obj.carrier A.property [Sum.inr (Sum.inr d)]).inv ≫
        (Scheme.Modules.pullback f).map a =
      (Scheme.Modules.pullback f).map ((tensorModuleRightUnit (domain A d)).inv ≫ a) := by
  simp only [domainIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Functor.map_comp]

/-- The embedding of a relation or a partial domain in Setting 10.1
agrees with its module pullback via `domainIso`. -/
theorem domainIso_embed (d : Slot sig) :
    (domainIso f A d).hom ≫ embed (schemeStructurePullback f A) d =
      (Scheme.Modules.pullback f).map (embed A d) :=
  domainIso_unary f A d (A.obj.total (includeDomain sig d))

/-- The same `domainIso` identifies the value map of a partial operation
in Setting 10.1 with its module pullback. -/
theorem domainIso_value (p : sig.Partial) :
    (domainIso f A (.inr p)).hom ≫ value (schemeStructurePullback f A) p =
      (Scheme.Modules.pullback f).map (value A p) :=
  domainIso_unary f A (.inr p) (A.obj.total (Sum.inr (Sum.inr (Sum.inr p))))

end SHIGURE.DomainCover
