import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsSignature
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeNames

/-! # Declaration names of the expanded tensor signature in Definition 10.4

## Implementation notes

Keep both auxiliary sorts for each selected relation or partial
operation. Rebuilding the ambient tensor at this stage would change
the chosen frame. Retaining its name allows the standard coefficient
comparison of Part II to act on the entire expanded signature.
-/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u v w t a b c d
variable {σ τ : Signature.{u}} (n : SignatureNames σ τ)

/-- The selected relations and partial operators index their own domain slots. -/
def slotMap : Slot σ → Slot τ := Sum.map n.onRel n.onPartial

/-- Each original domain and ambient copy follows its slot. -/
def sortMap : Sorts σ → Sorts τ :=
  Sum.map n.onSort (Sum.map (slotMap n) (slotMap n))

/-- Retain the frame, embedding, and value symbols of each selected declaration. -/
def symbolMap : Symbols σ → Symbols τ :=
  Sum.map n.onTotal (Sum.map (slotMap n) (Sum.map (slotMap n) n.onPartial))

/-- A selected slot retains repeated inputs in their original order. -/
theorem inputs_map (d : Slot σ) :
    (inputs σ d).map n.onSort = inputs τ (slotMap n d) := by
  cases d with
  | inl r => exact n.relInputs r
  | inr p => exact congrArg Arity.inputs (n.partialArity p)

/-- The declaration comparison of Definition 10.4 for total tensor
presentations, including both auxiliary sorts and every partial value. -/
def expandedNames : SignatureNames (expanded σ) (expanded τ) where
  onSort := sortMap n
  onTotal := symbolMap n
  onQuantity := n.onQuantity
  onRel := PEmpty.elim
  onPartial := PEmpty.elim
  totalArity o := by
    rcases o with o | d | d | p
    · have h := congrArg (fun a => (⟨a.inputs.map Sum.inl, Sum.inl a.output⟩ : Arity (Sorts τ)))
        (n.totalArity o)
      simp only [List.map_map] at h
      simpa only [expanded, List.map_map] using h
    · have h := congrArg (List.map (Sum.inl : τ.SortType → Sorts τ)) (inputs_map n d)
      simp only [List.map_map] at h
      simp only [expanded, List.map_map]
      exact congrArg (fun l => (⟨l, Sum.inr (Sum.inl (slotMap n d))⟩ : Arity (Sorts τ))) h
    · rfl
    · exact congrArg (fun s => (⟨[Sum.inr (Sum.inr (Sum.inr (n.onPartial p)))], Sum.inl s⟩ :
        Arity (Sorts τ))) (congrArg Arity.output (n.partialArity p))
  quantityArity q := by
    have h := congrArg (fun a => (⟨a.inputs.map Sum.inl, Sum.inl a.output⟩ : Arity (Sorts τ)))
      (n.quantityArity q)
    simp only [List.map_map] at h
    simpa only [expanded, List.map_map] using h
  relInputs r := nomatch r
  partialArity p := nomatch p

end SHIGURE.TensorDomains
