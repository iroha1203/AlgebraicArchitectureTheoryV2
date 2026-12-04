import Formal.SHIGURE.Part1.SelectedPresentation

/-! # Composition of typed signature names

The composite preserves every ordered input and output sort for all primitive families.
This Part I module owns the operation independently of polynomial realizations.
-/

universe u

namespace SHIGURE

namespace SignatureNames

/-- Compose typed primitive names in their actual argument order. Each arity
proof comes from the two original arities and composition of list maps. -/
@[simps] def comp {S T U : Signature.{u}} (g : SignatureNames T U)
    (f : SignatureNames S T) : SignatureNames S U where
  onSort := g.onSort ∘ f.onSort
  onTotal := g.onTotal ∘ f.onTotal
  onRel := g.onRel ∘ f.onRel
  onPartial := g.onPartial ∘ f.onPartial
  onQuantity := g.onQuantity ∘ f.onQuantity
  totalArity op := by
    have h := congrArg (fun a : Arity T.SortType =>
      (⟨a.inputs.map g.onSort, g.onSort a.output⟩ : Arity U.SortType)) (f.totalArity op)
    simpa only [List.map_map, Function.comp_apply] using h.trans (g.totalArity _)
  relInputs r := by
    have h := congrArg (List.map g.onSort) (f.relInputs r)
    simpa only [List.map_map] using h.trans (g.relInputs _)
  partialArity op := by
    have h := congrArg (fun a : Arity T.SortType =>
      (⟨a.inputs.map g.onSort, g.onSort a.output⟩ : Arity U.SortType)) (f.partialArity op)
    simpa only [List.map_map, Function.comp_apply] using h.trans (g.partialArity _)
  quantityArity q := by
    have h := congrArg (fun a : Arity T.SortType =>
      (⟨a.inputs.map g.onSort, g.onSort a.output⟩ : Arity U.SortType)) (f.quantityArity q)
    simpa only [List.map_map, Function.comp_apply] using h.trans (g.quantityArity _)

end SignatureNames

end SHIGURE
