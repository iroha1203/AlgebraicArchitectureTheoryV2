import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsSignature

/-! # Present arbitrary quasi-coherent domains of Construction 4.8 -/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u
variable {X : Scheme.{u}} {sig : Signature.{u}}
  (A : QuasiCoherentSchemeTensorStructure X sig)
  (D : Slot sig → X.Modules) (qc : ∀ d, IsQuasiCoherentModule (D d))
  (j : ∀ d, D d ⟶ tensorModules A.obj.carrier (inputs sig d))
  (p : ∀ t, D (.inr t) ⟶ A.obj.carrier (sig.partialArity t).output)

/-- Place each actual input tensor and each specified domain among the carriers. -/
def family : Sorts sig → X.Modules
  | .inl s => A.obj.carrier s
  | .inr (.inl d) => tensorModules A.obj.carrier (inputs sig d)
  | .inr (.inr d) => D d

/-- Express each of the primitive maps as a total operation. -/
def present : Presentation X sig :=
  ⟨{ carrier := family A D
     total := fun o => match (show Symbols sig from o) with
       | .inl t => (tensorModulesReindexIso Sum.inl (family A D)
           (sig.totalArity t).inputs).inv ≫ A.obj.total t
       | .inr (.inl d) => (tensorModulesReindexIso Sum.inl (family A D) (inputs sig d)).inv
       | .inr (.inr (.inl d)) => (tensorModuleRightUnit (D d)).hom ≫ j d
       | .inr (.inr (.inr t)) => (tensorModuleRightUnit (D (.inr t))).hom ≫ p t
     quantity := fun q => (tensorModulesReindexIso Sum.inl (family A D)
        (sig.quantityArity q).inputs).inv ≫ A.obj.quantity q }, by
      intro s
      rcases s with s | (d | d)
      · exact A.property s
      · exact tensorModules_isQuasiCoherent _ A.property (inputs sig d)
      · exact qc d⟩

/-- For the standard presentation the comparison is the identity. -/
theorem present_frame (d : Slot sig) : frame (present A D qc j p) d =
    𝟙 (tensorModules A.obj.carrier (inputs sig d)) :=
  (tensorModulesReindexIso Sum.inl (family A D) (inputs sig d)).hom_inv_id

/-- Reading the domain map returns the original inclusion. -/
theorem present_embed (d : Slot sig) : embed (present A D qc j p) d = j d :=
  (tensorModuleRightUnit (D d)).inv_hom_id_assoc (j d)

/-- No extension off the partial domain is needed. -/
theorem present_value (t : sig.Partial) : value (present A D qc j p) t = p t :=
  (tensorModuleRightUnit (D (.inr t))).inv_hom_id_assoc (p t)

/-- Validity is exactly the monicity of the supplied maps. -/
theorem present_valid : valid sig X (present A D qc j p) ↔ ∀ d, Mono (j d) := by
  apply forall_congr'
  intro d
  rw [present_frame, present_embed]
  exact and_iff_right inferInstance

/-- Form a model from the arbitrary data of Setting 10.1. -/
def ofDomains (hj : ∀ d, Mono (j d)) : Model X sig :=
  ⟨present A D qc j p, (present_valid A D qc j p).mpr hj⟩

end SHIGURE.TensorDomains
