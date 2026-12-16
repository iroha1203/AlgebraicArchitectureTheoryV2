import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverValid

/-! # Pullback of the actual finite tensor of the input sorts -/

noncomputable section
namespace SHIGURE.DomainCover
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
universe u
variable {X Y : Scheme.{u}} {sig : Signature.{u}} (f : Y ⟶ X) (A : Presentation X sig)

/-- Use the comparison of Part II on the original carrier list. -/
def inputsIso (d : Slot sig) :
    (Scheme.Modules.pullback f).obj (tensorModules (carrier A) (inputs sig d)) ≅
      tensorModules (carrier (schemeStructurePullback f A)) (inputs sig d) :=
  tensorModulesPullbackIso f (carrier A) (fun s => A.property (Sum.inl s)) (inputs sig d)

/-- Compose the reindexing comparison with a primitive map after pullback. -/
private theorem reindex_map {S T : Type u} (r : S → T) (E : T → X.Modules)
    (h : ∀ t, IsQuasiCoherentModule (E t)) (ss : List S) {N : X.Modules}
    (t : tensorModules E (ss.map r) ⟶ N) :
    (tensorModulesPullbackIso f (fun s => E (r s)) (fun s => h (r s)) ss).hom ≫
      (tensorModulesReindexIso r (fun s => (Scheme.Modules.pullback f).obj (E s)) ss).hom ≫
        (tensorModulesPullbackIso f E h (ss.map r)).inv ≫ (Scheme.Modules.pullback f).map t =
    (Scheme.Modules.pullback f).map ((tensorModulesReindexIso r E ss).hom ≫ t) := by
  rw [← Category.assoc, ← tensorModulesReindexIso_pullback f r E h ss, Category.assoc,
    Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_comp]

/-- Pullback of the auxiliary comparison is the original comparison
on the pulled-back carriers, via the finite tensor isomorphism. -/
theorem inputsIso_frame (d : Slot sig) :
    (inputsIso f A d).hom ≫ frame (schemeStructurePullback f A) d =
      (Scheme.Modules.pullback f).map (frame A d) := by
  exact reindex_map f Sum.inl A.obj.carrier A.property (inputs sig d)
    (A.obj.total (identify sig d))

end SHIGURE.DomainCover
