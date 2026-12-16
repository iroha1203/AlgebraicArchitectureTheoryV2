import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclRules

/-! # Inclusions between the actual signatures of selected contexts -/

noncomputable section
namespace SHIGURE.SheafBridge
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}

/-- A nested selection changes only the proof that a sort was retained. -/
abbrev includeSort (h : U ≤ V) (s : SortName U) : SortName V := ⟨s.val, h s.property⟩

/-- Each occurrence of a sort survives, in its original position. -/
theorem include_context (h : U ≤ V) (Γ : List P.signature.SortType)
    (kept : Declaration.sorts Γ ⊆ U.declarations) :
    (context Γ kept).map (includeSort h) = context Γ (kept.trans h) := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih =>
    rw [context_cons, List.map_cons, context_cons, ih]

/-- The arity at the larger context is exactly the retyped smaller one. -/
theorem include_arity (h : U ≤ V) (op : Operation P.signature)
    (keep : Declaration.ofOperation op ∈ U.declarations) :
    (⟨(arity op keep).inputs.map (includeSort h), includeSort h (arity op keep).output⟩ :
      Arity (SortName V)) = arity op (h keep) := by
  unfold arity
  dsimp only
  rw [include_context]

/-- Include all five kinds of primitive names between the selected signatures. -/
def inclusion (h : U ≤ V) : SignatureNames (signature U) (signature V) where
  onSort := includeSort h
  onTotal f := ⟨f.val, h f.property⟩
  onRel r := ⟨r.val, h r.property⟩
  onPartial p := ⟨p.val, h p.property⟩
  onQuantity q := ⟨q.val, h q.property⟩
  totalArity f := include_arity h (.total f.val) f.property
  relInputs r := include_context h _ (DeclarationContext.relationInputs r.val r.property)
  partialArity p := include_arity h (.partialOp p.val) p.property
  quantityArity q := include_arity h (.quantity q.val) q.property

end SHIGURE.SheafBridge
