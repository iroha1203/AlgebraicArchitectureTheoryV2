import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedTransport

/-! # Every original isomorphism of fixed copying states -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CopyingTheory.FixedCopyingModel

open AlgebraicGeometry CategoryTheory

variable {S : Theory.{u}} {K : Signature.{u}} {X : Scheme.{u}}
  {names : Subsignature K S.signature}
  {data : SheafStructure K (Scheme.zariskiTopology.over X)}

/-- The inverse of an actual native isomorphism with shared identity also
acts by shared identity on all of its carrier sheaves. -/
private theorem fixes_inverse {A B : FixedCopyingModel names data}
    (e : A.model ≅ B.model) (he : FixesCarriers A B e.hom) :
    FixesCarriers B A e.inv := by
  intro s
  let p := (A.carrier_eq s).trans (B.carrier_eq s).symm
  have component := congrArg
    (fun f : A.model ⟶ A.model => f.hom.onSort (names.val.onSort s)) e.hom_inv_id
  change e.hom.hom.onSort (names.val.onSort s) ≫ e.inv.hom.onSort (names.val.onSort s) = 𝟙 _ at component
  have hhom : e.hom.hom.onSort (names.val.onSort s) = eqToHom p := he s
  rw [hhom] at component
  change e.inv.hom.onSort (names.val.onSort s) = eqToHom p.symm
  calc
    _ = 𝟙 _ ≫ e.inv.hom.onSort (names.val.onSort s) := (Category.id_comp _).symm
    _ = (eqToHom p.symm ≫ eqToHom p) ≫ e.inv.hom.onSort (names.val.onSort s) := by
      rw [eqToHom_trans]
      rfl
    _ = _ := by rw [Category.assoc, component, Category.comp_id]

/-- Original native state isomorphisms whose forward arrow fixes the named
shared carriers are exactly the isomorphisms in the existing fixed category.
The inverse construction retains the entire original inverse arrow. -/
def fixedIsoEquiv (A B : FixedCopyingModel names data) :
    (A ≅ B) ≃ {e : A.model ≅ B.model // FixesCarriers A B e.hom} where
  toFun e := ⟨(forget (names := names) (data := data)).mapIso e, Hom.fixes e.hom⟩
  invFun e :=
    ⟨Hom.mk e.val.hom e.property, Hom.mk e.val.inv (fixes_inverse e.val e.property),
      Hom.ext e.val.hom_inv_id, Hom.ext e.val.inv_hom_id⟩
  left_inv e := by
    apply Iso.ext
    apply Hom.ext
    rfl
  right_inv e := by
    apply Subtype.ext
    apply Iso.ext
    rfl

end SHIGURE.SemanticChanges.CopyingTheory.FixedCopyingModel
