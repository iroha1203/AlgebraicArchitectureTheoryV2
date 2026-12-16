import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverInputs
import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverUnary

/-! # Flat restriction of the actual submodule and partial map -/

noncomputable section
namespace SHIGURE.DomainCover
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
universe u
variable {X Y : Scheme.{u}} {sig : Signature.{u}}
    (f : Y ⟶ X) [Flat f] (A : TensorDomains.Model X sig)

/-- The pullback of the actual submodule is identified with the domain
of the pulled-back model over the comparison of the ordered input tensors. -/
theorem pull_inclusion (d : Slot sig) :
    (domainIso f A.obj d).hom ≫ inclusion ((pull sig f).obj A) d =
      (Scheme.Modules.pullback f).map (inclusion A d) ≫ (inputsIso f A.obj d).hom := by
  let B := (pull sig f).obj A
  letI := (B.property d).1
  apply (cancel_mono (frame B.obj d)).mp
  rw [Category.assoc, inclusion_to_ambient, Category.assoc]
  change (domainIso f A.obj d).hom ≫ embed (schemeStructurePullback f A.obj) d =
    (Scheme.Modules.pullback f).map (inclusion A d) ≫
      (inputsIso f A.obj d).hom ≫ frame (schemeStructurePullback f A.obj) d
  rw [domainIso_embed, inputsIso_frame, ← CategoryTheory.Functor.map_comp, inclusion_to_ambient]

/-- The very same isomorphism of source modules identifies the partial
value on the restricted model with the pulled-back partial value. -/
theorem pull_value (p : sig.Partial) :
    (domainIso f A.obj (.inr p)).hom ≫ value ((pull sig f).obj A).obj p =
      (Scheme.Modules.pullback f).map (value A.obj p) :=
  domainIso_value f A.obj p

/-- The base change of the relation or partial domain is monic even
as a morphism of arbitrary module sheaves. -/
theorem pull_mono (d : Slot sig) :
    Mono ((Scheme.Modules.pullback f).map (inclusion A d)) :=
  TensorMono.flat_mono f (A.obj.property (Sum.inr (Sum.inr d)))
    (tensorModules_isQuasiCoherent (carrier A.obj) (fun s => A.obj.property (Sum.inl s))
      (inputs sig d)) (inclusion A d)

end SHIGURE.DomainCover
