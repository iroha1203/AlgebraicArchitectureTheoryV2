import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverValid
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsRank

/-!
# Transport of tensor domains in Theorem 10.3

The isomorphisms on the pieces of Definition 10.2 identify the primitive
operations by conjugation. This transports the frame and inclusion tests
before restricting the descent comparison to valid presentations.
-/

namespace SHIGURE.DomainCover
open AlgebraicGeometry CategoryTheory RealizationFamilies TensorDomains
universe u
variable {X : Scheme.{u}} {sig : Signature.{u}}

section Total

variable {A B : QuasiCoherentSchemeTensorStructure X sig}

/-- Solve the preservation square of a total operation for the target
map using the ordered tensor of the isomorphisms on its inputs. -/
private theorem total_eq_of_iso (e : A ≅ B) (o : sig.Total) :
    B.obj.total o =
      (tensorModulesIso (TensorLaws.carrierIsoOfIso e) (sig.totalArity o).inputs).inv ≫
        A.obj.total o ≫ (TensorLaws.carrierIsoOfIso e (sig.totalArity o).output).hom := by
  rw [Iso.eq_inv_comp]
  exact (e.hom.hom.preservesTotal o).symm

/-- Transport the isomorphism test used for the tensor frame in
`valid_iff` along a structure isomorphism of Theorem 10.3. -/
theorem total_isIso_of_iso (e : A ≅ B) (o : sig.Total) (h : IsIso (A.obj.total o)) :
    IsIso (B.obj.total o) := by
  rw [total_eq_of_iso e o]
  infer_instance

/-- Transport the monomorphism test used for the domain inclusion in
`valid_iff` along a structure isomorphism of Theorem 10.3. -/
theorem total_mono_of_iso (e : A ≅ B) (o : sig.Total) (h : Mono (A.obj.total o)) :
    Mono (B.obj.total o) := by
  rw [total_eq_of_iso e o]
  infer_instance

end Total

/-- Theorem 10.3, tensor case. An isomorphism of the presentations
transports the submodule conditions of Setting 10.1 for every relation
and partial operation. -/
theorem valid_of_iso {A B : TensorDomains.Presentation X sig}
    (e : A ≅ B) (h : TensorDomains.valid sig X A) : TensorDomains.valid sig X B := by
  rw [valid_iff] at h ⊢
  intro d
  exact ⟨total_isIso_of_iso e (identify sig d) (h d).1,
    total_mono_of_iso e (includeDomain sig d) (h d).2⟩

end SHIGURE.DomainCover
