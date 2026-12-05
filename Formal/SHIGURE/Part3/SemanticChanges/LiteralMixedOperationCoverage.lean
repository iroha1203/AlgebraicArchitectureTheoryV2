import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedNames
import Formal.SHIGURE.Part3.SemanticChanges.SharedPrimitiveNameCoverage

/-! # Every mixed operation is an endpoint operation or an added H

Construction 7.5 retains all original operations, sharing fixed ones once,
and adds precisely the variable-sort unary maps. This exhaustive API also
covers partial values and quantities with their original input/result sorts.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixed
open CategoryTheory SharedPrimitiveNames
variable {K : Signature.{u}}

/-- Construction 7.5 API: every operation is in an original endpoint image or is an actual added H symbol. -/
theorem operation_coverage (P Q : ClosedFixedTheory K) (f : P ⟶ Q) (op : Operation (signature P Q f)) :
    (∃ p, (leftNames P Q f).val.operation p = op) ∨
    (∃ q, (rightNames P Q f).val.operation q = op) ∨
    (∃ s : VariableSort P, @Operation.total (signature P Q f) (Sum.inr s) = op) := by
  cases op with
  | total n =>
    cases n with
    | inr s => exact Or.inr (Or.inr ⟨s, rfl⟩)
    | inl n =>
      rcases left_or_right P.names.val.onTotal Q.names.val.onTotal P.names.property.2.1 n with ⟨p, same⟩ | ⟨q, same⟩
      · exact Or.inl ⟨.total p, congrArg (fun v => @Operation.total (signature P Q f) (Sum.inl v)) same⟩
      · exact Or.inr (Or.inl ⟨.total q, congrArg (fun v => @Operation.total (signature P Q f) (Sum.inl v)) same⟩)
  | partialOp n =>
    rcases left_or_right P.names.val.onPartial Q.names.val.onPartial P.names.property.2.2.2.1 n with ⟨p, same⟩ | ⟨q, same⟩
    · exact Or.inl ⟨.partialOp p, congrArg Operation.partialOp same⟩
    · exact Or.inr (Or.inl ⟨.partialOp q, congrArg Operation.partialOp same⟩)
  | quantity n =>
    rcases left_or_right P.names.val.onQuantity Q.names.val.onQuantity P.names.property.2.2.2.2 n with ⟨p, same⟩ | ⟨q, same⟩
    · exact Or.inl ⟨.quantity p, congrArg Operation.quantity same⟩
    · exact Or.inr (Or.inl ⟨.quantity q, congrArg Operation.quantity same⟩)

end SHIGURE.SemanticChanges.LiteralMixed
