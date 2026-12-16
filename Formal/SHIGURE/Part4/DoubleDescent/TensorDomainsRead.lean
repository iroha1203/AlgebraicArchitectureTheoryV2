import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsSignature

/-! # Reading the original primitive operations and all domain maps -/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u
variable {X : Scheme.{u}} {sig : Signature.{u}}

/-- Remove the auxiliary sorts, retaining all original total operations
and quantities with the tensor inputs in their original order. -/
def original (A : Presentation X sig) : QuasiCoherentSchemeTensorStructure X sig :=
  ⟨{ carrier := carrier A
     total t := (tensorModulesReindexIso Sum.inl A.obj.carrier
        (sig.totalArity t).inputs).hom ≫ A.obj.total (Sum.inl t)
     quantity q := (tensorModulesReindexIso Sum.inl A.obj.carrier
        (sig.quantityArity q).inputs).hom ≫ A.obj.quantity q },
    fun s => A.property (Sum.inl s)⟩

/-- An arrow of the unexpanded structures, together with the induced
maps on the specified submodules of the input tensors. -/
structure LinearArrow (A B : Model X sig) where
  /-- The original carrier maps preserve every total operation and quantity. -/
  base : original A.obj ⟶ original B.obj
  /-- Each relation or partial domain maps into its counterpart. -/
  onDomain (d : Slot sig) : domain A.obj d ⟶ domain B.obj d
  /-- The map is over the ordered tensor of the given carrier maps. -/
  comm (d : Slot sig) : onDomain d ≫ inclusion B d =
    inclusion A d ≫ tensorModulesMap base.hom.onSort (inputs sig d)
  /-- The operation on the domain is preserved. -/
  preserves (p : sig.Partial) : onDomain (.inr p) ≫ value B.obj p =
    value A.obj p ≫ base.hom.onSort (sig.partialArity p).output

/-- The arrows on the original carriers uniquely determine all domain maps. -/
@[ext] theorem LinearArrow.ext {A B : Model X sig} {f g : LinearArrow A B}
    (h : f.base = g.base) : f = g := by
  have e : f.onDomain = g.onDomain := by
    funext d
    apply (cancel_mono (inclusion B d)).mp
    rw [f.comm, g.comm, h]
  cases f
  cases g
  cases h
  cases e
  rfl

end SHIGURE.TensorDomains
