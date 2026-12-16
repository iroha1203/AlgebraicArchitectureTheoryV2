import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsRead
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsConstruction

/-!
# Recovering the tensor data of Setting 10.1

## Implementation notes

Reading the standard presentation recovers the given structure by equality.
For an arbitrary presentation, the auxiliary copy of each input tensor may
be a different module. The comparison uses its specified frame and fixes
the original carriers and domains, so no choice of representatives of
subobjects is needed.
-/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u
variable {X : Scheme.{u}} {sig : Signature.{u}}

/-- For a valid presentation of Setting 10.1 the frame identifies the
actual inclusion into the input tensor with the unary embedding. -/
theorem inclusion_to_ambient (B : Model X sig) (d : Slot sig) :
    inclusion B d ≫ frame B.obj d = embed B.obj d := by
  letI := (B.property d).1
  unfold inclusion
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

section
variable (A : QuasiCoherentSchemeTensorStructure X sig)
  (D : Slot sig → X.Modules) (qc : ∀ d, IsQuasiCoherentModule (D d))
  (j : ∀ d, D d ⟶ tensorModules A.obj.carrier (inputs sig d))
  (p : ∀ t, D (.inr t) ⟶ A.obj.carrier (sig.partialArity t).output)
  (hj : ∀ d, Mono (j d))

/-- The original sorts in the presentation of Setting 10.1 retain the
given quasi-coherent carriers. -/
theorem ofDomains_carrier (s : sig.SortType) :
    carrier (ofDomains A D qc j p hj).obj s = A.obj.carrier s := rfl

/-- The ordered-input comparisons cancel on each total operation,
including specified elements viewed as nullary operations. -/
theorem original_ofDomains_total (t : sig.Total) :
    (original (ofDomains A D qc j p hj).obj).obj.total t = A.obj.total t :=
  (tensorModulesReindexIso Sum.inl (family A D)
    (sig.totalArity t).inputs).hom_inv_id_assoc (A.obj.total t)

/-- The same cancellation recovers each primitive quantity of Setting 10.1. -/
theorem original_ofDomains_quantity (q : sig.Quantity) :
    (original (ofDomains A D qc j p hj).obj).obj.quantity q = A.obj.quantity q :=
  (tensorModulesReindexIso Sum.inl (family A D)
    (sig.quantityArity q).inputs).hom_inv_id_assoc (A.obj.quantity q)

/-- Removing the auxiliary sorts from the standard presentation recovers
the full quasi-coherent structure of total operations and quantities. -/
theorem original_ofDomains : original (ofDomains A D qc j p hj).obj = A := by
  apply ObjectProperty.FullSubcategory.ext
  apply SchemeTensorStructure.ext
  · rfl
  · exact heq_of_eq (funext (original_ofDomains_total A D qc j p hj))
  · exact heq_of_eq (funext (original_ofDomains_quantity A D qc j p hj))

/-- The domain sort recovers the specified relation or partial domain. -/
theorem ofDomains_domain (d : Slot sig) :
    domain (ofDomains A D qc j p hj).obj d = D d := rfl

/-- Monicity in Setting 10.1 gives a model whose actual inclusion in
the tensor of the original inputs is the specified submodule map. -/
theorem ofDomains_inclusion (d : Slot sig) :
    inclusion (ofDomains A D qc j p hj) d = j d := by
  have h := inclusion_to_ambient (ofDomains A D qc j p hj) d
  change inclusion (ofDomains A D qc j p hj) d ≫ frame (present A D qc j p) d =
    embed (present A D qc j p) d at h
  rw [present_frame, present_embed] at h
  exact (Category.comp_id _).symm.trans h

/-- Reading a partial operation on the specified domain returns its
given linear map, by the unary tensor comparison. -/
theorem ofDomains_value (t : sig.Partial) :
    value (ofDomains A D qc j p hj).obj t = p t :=
  present_value A D qc j p t

end

end SHIGURE.TensorDomains
