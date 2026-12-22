import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainExtension
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainLaws

/-! # The carrier functor and the forward hom correspondence

## Implementation notes

The native projection retains the linear maps on the original sorts.
After assembly this is the function forgetting the proofs in the
pointwise hom correspondence. Its functor laws therefore describe the
identities and composites of the original maps. Imposing any two
families of Laws leaves this hom correspondence unchanged.
-/

noncomputable section
universe u w

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SHIGURE.TensorDomains (original originalMap expanded)

variable (X : Scheme.{u}) (σ : Signature.{u})

/-- Forget the auxiliary domains and input copies in a native comparison. -/
def forgetWitnesses :
    SHIGURE.TensorDomains.Model X σ ⥤ QuasiCoherentSchemeTensorStructure X σ where
  obj A := original A.obj
  map m := originalMap m.hom
  map_id _ := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun _ => rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun _ => rfl)

/-- Assemble the table on the original sorts, total operations and quantities. -/
def carrierFunctor : Tables X σ ⥤ QuasiCoherentSchemeTensorStructure X σ :=
  assembly X σ ⋙ forgetWitnesses X σ

variable {X σ} {A B C : Tables X σ}

/-- The underlying comparison in the bijection is the actual functor map. -/
theorem forwardEquiv_apply (f : A ⟶ B) :
    (forwardEquiv A B f).val = (carrierFunctor X σ).map f := rfl

/-- Forward tests return the diagonal on every original carrier. -/
theorem forward_id (A : Tables X σ) : (forwardEquiv A A (𝟙 A)).val = 𝟙 _ :=
  (carrierFunctor X σ).map_id A

/-- The pointwise extension of a composite has the prescribed composite
on all original carriers, including when neither map is invertible. -/
theorem forward_comp (f : A ⟶ B) (g : B ⟶ C) :
    (forwardEquiv A C (f ≫ g)).val = (forwardEquiv A B f).val ≫ (forwardEquiv B C g).val :=
  (carrierFunctor X σ).map_comp f g

variable {k : Type u} [CommRing k] {I : Type w}
  {P : AffineLawPresentation k (expanded σ)} {L : I → DomainLaws.Clause σ}
  {b : X ⟶ Spec (CommRingCat.of k)}

/-- No additional witness map or Law proof is needed to compare two
given models of the simultaneous equations and inclusions. -/
def modelForwardEquiv (A B : Models P L b) :
    (A ⟶ B) ≃ {m : CarrierMap A.obj B.obj // Preserves m} :=
  (show (A ⟶ B) ≃ (A.obj ⟶ B.obj) from
    ⟨fun f => f.hom, ObjectProperty.homMk, fun _ => rfl, fun _ => rfl⟩).trans
      (forwardEquiv A.obj B.obj)

/-- The bijection on Law models retains precisely the maps on the original
sorts of the assembled model. -/
theorem modelForwardEquiv_apply {A B : Models P L b} (f : A ⟶ B) :
    (modelForwardEquiv A B f).val =
      (forgetWitnesses X σ).map ((modelAssembly P L b).map f).hom := rfl

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
