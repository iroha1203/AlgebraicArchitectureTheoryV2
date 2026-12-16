import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeStructure

/-!
# Recovering a sheaf structure from its declarations in Theorem 10.3

## Implementation notes

Each primitive sees the same ordered tuple through the inclusion of its own
scope. We pull the domain and its map back together in a `PartialValue`.
Extending the map to all inputs would require values outside its domain.
-/

noncomputable section
namespace SHIGURE.SheafBridge
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected DeclFields SheafDecl

universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} {B : Scheme.{u}}

/-- Read the primitives of Setting 10.1 in their individual declaration scopes.
The carriers are unchanged and the Law tests remain separate. -/
def decompose (A : Whole B U) : LocalData B U where
  carrier s h := A.carrier ⟨s, h⟩
  value d h := by
    cases d with
    | sort _ => exact PUnit.unit
    | law _ => exact PUnit.unit
    | total f =>
      exact (atInputs (includeSort (inside h)) A.carrier
        (congrArg Arity.inputs ((inclusion (inside h)).totalArity ⟨f, retained _⟩))).hom ≫
          A.total ⟨f, h⟩
    | relation r =>
      exact (A.relation ⟨r, h⟩).preimage (atInputs (includeSort (inside h)) A.carrier
        ((inclusion (inside h)).relInputs ⟨r, retained _⟩)).hom
    | partialOp p =>
      exact movePartial (atInputs (includeSort (inside h)) A.carrier
        (congrArg Arity.inputs ((inclusion (inside h)).partialArity ⟨p, retained _⟩))).symm
        (Iso.refl (A.carrier ((signature U).partialArity ⟨p, h⟩).output))
        ⟨A.partialDomain ⟨p, h⟩, A.partialValue ⟨p, h⟩⟩
    | quantity q =>
      exact (atInputs (includeSort (inside h)) A.carrier
        (congrArg Arity.inputs ((inclusion (inside h)).quantityArity ⟨q, retained _⟩))).hom ≫
          A.quantity ⟨q, h⟩

/-- For the relation of Setting 10.1, preimages under inverse tuple
identifications recover the original subsheaf. -/
theorem preimage_hom_inv {X Y : ZariskiSheaf B} (i : X ≅ Y) (D : SheafPredicate Y) :
    (D.preimage i.hom).preimage i.inv = D :=
  congrArg (fun f : Y ⟶ Y => D.preimage f) i.inv_hom_id

/-- The same cancellation for a partial operation in Setting 10.1 also
recovers its value on every section of the specified domain. -/
theorem movePartial_symm_cancel {X Y Z : ZariskiSheaf B} (i : X ≅ Y) (p : PartialValue Y Z) :
    movePartial i (Iso.refl Z) (movePartial i.symm (Iso.refl Z) p) = p := by
  let pull (f : Y ⟶ Y) : PartialValue Y Z :=
    ⟨p.domain.preimage f, SheafPredicate.mapAlong f (P := p.domain.preimage f)
      (Q := p.domain) le_rfl ≫ p.value⟩
  exact congrArg pull i.inv_hom_id

/-- Theorem 10.3, object comparison for the declaration presentation.
Every Chapter 4 structure is recovered with its actual interpretations. -/
theorem realize_decompose (A : Whole B U) : realize (decompose A) = A := by
  let assemble
      (t : ∀ f, sheafTuple A.carrier ((signature U).totalArity f).inputs ⟶
        A.carrier ((signature U).totalArity f).output)
      (r : ∀ a, SheafPredicate (sheafTuple A.carrier ((signature U).relInputs a)))
      (p : ∀ a, PartialValue (sheafTuple A.carrier ((signature U).partialArity a).inputs)
        (A.carrier ((signature U).partialArity a).output))
      (q : ∀ a, sheafTuple A.carrier ((signature U).quantityArity a).inputs ⟶
        A.carrier ((signature U).quantityArity a).output) : Whole B U :=
    ⟨A.carrier, t, r, fun a => (p a).domain, fun a => (p a).value, q⟩
  let D := decompose A
  have ht : (realize D).total = A.total := by
    funext f
    exact Iso.inv_hom_id_assoc (atInputs (includeSort (inside f.property)) A.carrier
      (congrArg Arity.inputs ((inclusion (inside f.property)).totalArity ⟨f.val, retained _⟩)))
      (A.total f)
  have hr : (realize D).relation = A.relation := by
    funext r
    exact preimage_hom_inv (atInputs (includeSort (inside r.property)) A.carrier
      ((inclusion (inside r.property)).relInputs ⟨r.val, retained _⟩)) (A.relation r)
  have hp : fullPartial D = fun p => ⟨A.partialDomain p, A.partialValue p⟩ := by
    funext p
    exact movePartial_symm_cancel (atInputs (includeSort (inside p.property)) A.carrier
      (congrArg Arity.inputs ((inclusion (inside p.property)).partialArity ⟨p.val, retained _⟩)))
      ⟨A.partialDomain p, A.partialValue p⟩
  have hq : (realize D).quantity = A.quantity := by
    funext q
    exact Iso.inv_hom_id_assoc (atInputs (includeSort (inside q.property)) A.carrier
      (congrArg Arity.inputs ((inclusion (inside q.property)).quantityArity ⟨q.val, retained _⟩)))
      (A.quantity q)
  change assemble (realize D).total (realize D).relation (fullPartial D) (realize D).quantity = A
  rw [ht, hr, hp, hq]

end SHIGURE.SheafBridge
