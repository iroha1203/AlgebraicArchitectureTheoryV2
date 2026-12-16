import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeTuple

/-! # Two occurrences of a single sort after declaration restriction -/

noncomputable section
namespace SHIGURE.SheafBridge.Example
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields

variable {P : PrimitivePresentation.{0}} {U V : DeclarationContext P} (B : Scheme.{0})
  (h : U ≤ V) (s : SortName U)

/-- First the true label, then the false one. -/
def pair (s : SortName U) : Assignment (fun _ => LocallyConstant B Bool) [s, s] :=
  Assignment.cons (LocallyConstant.const B true)
    (Assignment.cons (LocallyConstant.const B false) Assignment.empty)

/-- Both named entries survive the retyping and are still distinguishable. -/
theorem contrast [Nonempty B] :
    let g := includeSort h
    let e := tupleIso g (fun _ => constantCarrier B Bool) [s, s]
    let t := op (Over.mk (𝟙 B))
    let a : Assignment (fun _ => LocallyConstant B Bool) [g s, g s] := e.hom.val.app t (pair B s)
    a.head = LocallyConstant.const B true ∧ a.head ≠ a.tail.head := by
  refine ⟨rfl, fun k => ?_⟩
  have bad := congrArg (fun f : LocallyConstant B Bool => f (Classical.choice (inferInstance :
    Nonempty B))) k
  change true = false at bad
  cases bad

end SHIGURE.SheafBridge.Example
