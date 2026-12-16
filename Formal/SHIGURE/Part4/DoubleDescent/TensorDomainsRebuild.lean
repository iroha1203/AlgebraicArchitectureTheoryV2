import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsObjects
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsPrimitiveMaps
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsUnary

/-!
# Comparing a presentation with its reconstruction in Setting 10.1

## Implementation notes

The standard presentation uses the input tensor itself for the ambient
sort. Its isomorphism to the supplied presentation must therefore use
the frame on this sort. This allows the comparison to act identically
on the original sorts and all relation and partial domain modules.
-/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u
variable {X : Scheme.{u}} {sig : Signature.{u}} (B : Model X sig)

/-- Reconstruct the standard presentation of Setting 10.1 from the
original operations, domain inclusions and partial values read from `B`. -/
def rebuild : Model X sig :=
  ofDomains (original B.obj) (domain B.obj)
    (fun d => B.obj.property (Sum.inr (Sum.inr d)))
    (inclusion B) (value B.obj) (inclusion_mono B)

/-- Carrier comparisons for `rebuild`. Validity supplies the isomorphism
from the ordered input tensor to its auxiliary copy. -/
def rebuildSortIso (s : Sorts sig) : (rebuild B).obj.obj.carrier s ≅ B.obj.obj.carrier s :=
  match s with
  | .inl _ => Iso.refl _
  | .inr (.inl d) => by
    letI := (B.property d).1
    exact asIso (frame B.obj d)
  | .inr (.inr _) => Iso.refl _

/-- The comparison for `rebuild` preserves the original total operations,
the frames, the embeddings, and the given values on partial domains. -/
private theorem rebuild_total (o : (expanded sig).Total) :
    (rebuild B).obj.obj.total o ≫ (rebuildSortIso B ((expanded sig).totalArity o).output).hom =
      tensorModulesMap (fun s => (rebuildSortIso B s).hom) ((expanded sig).totalArity o).inputs ≫
        B.obj.obj.total o := by
  rcases o with t | (d | (d | t))
  · refine (total_iff (A := (rebuild B).obj) (B := B.obj)
      (fun s => (rebuildSortIso B s).hom) t).mpr ?_
    change (original (rebuild B).obj).obj.total t ≫ 𝟙 _ =
      tensorModulesMap (fun s => 𝟙 (carrier B.obj s)) (sig.totalArity t).inputs ≫
        (original B.obj).obj.total t
    rw [Category.comp_id, tensorModulesMap_id, Category.id_comp]
    unfold rebuild
    rw [original_ofDomains_total]
  · refine (frame_iff (A := (rebuild B).obj) (B := B.obj)
      (fun s => (rebuildSortIso B s).hom) d).mpr ?_
    change frame (rebuild B).obj d ≫ frame B.obj d =
      tensorModulesMap (fun s => 𝟙 (carrier B.obj s)) (inputs sig d) ≫ frame B.obj d
    rw [tensorModulesMap_id]
    have h : frame (rebuild B).obj d = 𝟙 (tensorModules (carrier B.obj) (inputs sig d)) :=
      present_frame (original B.obj) (domain B.obj)
        (fun e => B.obj.property (Sum.inr (Sum.inr e))) (inclusion B) (value B.obj) d
    rw [h]
  · refine (embed_iff (A := (rebuild B).obj) (B := B.obj)
      (fun s => (rebuildSortIso B s).hom) d).mpr ?_
    change embed (rebuild B).obj d ≫ frame B.obj d = 𝟙 _ ≫ embed B.obj d
    have h : embed (rebuild B).obj d = inclusion B d :=
      present_embed (original B.obj) (domain B.obj)
        (fun e => B.obj.property (Sum.inr (Sum.inr e))) (inclusion B) (value B.obj) d
    rw [h, inclusion_to_ambient, Category.id_comp]
  · refine (value_iff (A := (rebuild B).obj) (B := B.obj)
      (fun s => (rebuildSortIso B s).hom) t).mpr ?_
    change value (rebuild B).obj t ≫ 𝟙 _ = 𝟙 _ ≫ value B.obj t
    rw [Category.comp_id, Category.id_comp]
    unfold rebuild
    rw [ofDomains_value]

/-- The `rebuild` comparison fixes each quantity, since it acts by
identity on the original sorts and therefore on their ordered tensors. -/
private theorem rebuild_quantity (q : sig.Quantity) :
    (rebuild B).obj.obj.quantity q ≫
        (rebuildSortIso B ((expanded sig).quantityArity q).output).hom =
      tensorModulesMap (fun s => (rebuildSortIso B s).hom)
        ((expanded sig).quantityArity q).inputs ≫ B.obj.obj.quantity q := by
  refine (quantity_iff (A := (rebuild B).obj) (B := B.obj)
    (fun s => (rebuildSortIso B s).hom) q).mpr ?_
  change (original (rebuild B).obj).obj.quantity q ≫ 𝟙 _ =
    tensorModulesMap (fun s => 𝟙 (carrier B.obj s)) (sig.quantityArity q).inputs ≫
      (original B.obj).obj.quantity q
  rw [Category.comp_id, tensorModulesMap_id, Category.id_comp]
  unfold rebuild
  rw [original_ofDomains_quantity]

/-- Every valid presentation of Setting 10.1 is isomorphic as a model
to the standard presentation of its extracted data. -/
def rebuildIso : rebuild B ≅ B :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (schemeStructureIsoOfCarriers (rebuildSortIso B) (rebuild_total B) (rebuild_quantity B)))

/-- The forward map of `rebuildIso` acts by the given carrier comparisons. -/
theorem rebuildIso_hom_onSort (s : Sorts sig) :
    (rebuildIso B).hom.hom.hom.onSort s = (rebuildSortIso B s).hom := rfl

/-- The inverse map of `rebuildIso` uses the inverse frame on an ambient
sort and the identity on every original and domain sort. -/
theorem rebuildIso_inv_onSort (s : Sorts sig) :
    (rebuildIso B).inv.hom.hom.onSort s = (rebuildSortIso B s).inv := rfl

end SHIGURE.TensorDomains
