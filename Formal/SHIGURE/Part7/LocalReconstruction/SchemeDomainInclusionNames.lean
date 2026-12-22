import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangeValidity
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainComposite
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainReconstruction
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainInclusionNames

/-! # Declaration restriction for inclusions of module sheaves in Theorem 22.2a(1)

## Implementation notes

Retain the two auxiliary sorts of Setting 10.1 with each selected slot.
Choosing new copies of the ambient tensors would obscure the equality of
the unary embeddings. The two frames then give the same reindexing of
the common input list, so the original map between the domain sheaves
witnesses the factorization in either presentation.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SHIGURE.TensorDomains
open TensorBridge (atInputs atInputs_comp operation_shape)
open SHIGURE.Reconstruction.TensorDomains.Inclusions (renameAt rename)

variable {X : Scheme.{u}} {σ τ : Signature.{u}} (n : SignatureNames σ τ)
    (A : SHIGURE.TensorDomains.Model X τ)

/-- Restrict the expanded presentation of Setting 10.1 along the selected
names. The two validity tests follow from those of the original model. -/
def retained : SHIGURE.TensorDomains.Model X σ :=
  ⟨(retain n X).obj A.obj, valid_retain n A.obj A.property⟩

/-- The unary embedding of a retained slot has the same source and target.
The tensor comparison on its single input reduces to the identity. -/
private theorem embed_retained (d : Slot σ) :
    embed (retained n A).obj d = embed A.obj (slotMap n d) := by
  let D := domain A.obj (slotMap n d)
  let q := A.obj.obj.total (DomainCover.includeDomain τ (slotMap n d))
  change (tensorModuleRightUnit D).inv ≫ tensorModuleMap (𝟙 D) (𝟙 (unitModule X)) ≫ q =
    (tensorModuleRightUnit D).inv ≫ q
  rw [tensorModuleMap_id, Category.id_comp]

/-- In the retained frame the original sorts can be renamed before or
after passing to the expanded signature. Both routes preserve positions. -/
private theorem frame_retained (d : Slot σ) :
    frame (retained n A).obj d =
      (atInputs n.onSort (carrier A.obj) (inputs_map n d)).hom ≫ frame A.obj (slotMap n d) := by
  let E := A.obj.obj.carrier
  let x := inputs σ d
  let y := inputs τ (slotMap n d)
  let o : Sorts σ := .inr (.inl d)
  let q := A.obj.obj.total (DomainCover.identify τ (slotMap n d))
  have shape := (expandedNames n).totalArity (DomainCover.identify σ d)
  have p : (x.map Sum.inl).map (sortMap n) = y.map Sum.inl := congrArg Arity.inputs shape
  have t : x.map ((Sum.inl : τ.SortType → Sorts τ) ∘ n.onSort) = y.map Sum.inl := by
    rw [← List.map_map, inputs_map n d]
  have e := operation_shape (sortMap n) E ⟨x.map Sum.inl, o⟩ (y.map Sum.inl) p shape q
  refine (congrArg (fun m => (tensorModulesReindexIso Sum.inl
    (fun s => E (sortMap n s)) x).hom ≫ m) e).trans ?_
  change _ = (atInputs n.onSort (carrier A.obj) (inputs_map n d)).hom ≫
    (tensorModulesReindexIso Sum.inl E y).hom ≫ q
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun m => m ≫ q) ((atInputs_comp Sum.inl (sortMap n) E rfl p t).trans
    (atInputs_comp n.onSort Sum.inl E (inputs_map n d) rfl t).symm)

/-- The frame is invertible by Setting 10.1. Cancelling it compares the
actual inclusions of the selected slot in the ordered input tensors. -/
private theorem inclusion_retained (d : Slot σ) :
    inclusion (retained n A) d ≫ (atInputs n.onSort (carrier A.obj) (inputs_map n d)).hom =
      inclusion A (slotMap n d) := by
  letI := (A.property (slotMap n d)).1
  apply (cancel_mono (frame A.obj (slotMap n d))).mp
  rw [Category.assoc, ← frame_retained, inclusion_to_ambient, inclusion_to_ambient,
    embed_retained]

/-- Transport from a selected slot's arity back to the renamed list
leaves just the ordered reindexing used for the whole clause. -/
private theorem inputs_transport {I J : Type u} (f : I → J) (E : J → X.Modules)
    {x : List I} {y : List J} (h : x.map f = y) :
    (atInputs f E h).hom ≫ eqToHom (congrArg (tensorModules E) h.symm) =
      (tensorModulesReindexIso f E x).hom := by
  subst y
  exact Category.comp_id _

/-- Both declarations in a Law of Setting 10.1 use the same comparison,
even if the selection identifies some of their input sorts. -/
theorem arrow_retained {ss : List σ.SortType} (d : DomainLaws.At σ ss) :
    DomainLaws.arrow (retained n A) d ≫ (tensorModulesReindexIso n.onSort (carrier A.obj) ss).hom =
      DomainLaws.arrow A (renameAt n d) := by
  obtain ⟨d, rfl⟩ := d
  change (inclusion (retained n A) d ≫ 𝟙 _) ≫ _ =
    inclusion A (slotMap n d) ≫ eqToHom (congrArg (tensorModules (carrier A.obj)) (inputs_map n d).symm)
  rw [Category.comp_id, ← inclusion_retained, Category.assoc, inputs_transport]

/-- For Theorem 22.2a(1), declaration restriction preserves and reflects
the renamed inclusion Law on every scheme model of Setting 10.1. -/
theorem holds_retained_iff (c : DomainLaws.Clause σ) :
    DomainLaws.Holds (retained n A) c ↔ DomainLaws.Holds A (rename n c) := by
  rw [DomainLaws.holds_iff_factor, DomainLaws.holds_iff_factor]
  refine exists_congr fun g => ?_
  rw [← cancel_mono (tensorModulesReindexIso n.onSort (carrier A.obj) c.1).hom,
    Category.assoc, arrow_retained, arrow_retained]
  rfl

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
