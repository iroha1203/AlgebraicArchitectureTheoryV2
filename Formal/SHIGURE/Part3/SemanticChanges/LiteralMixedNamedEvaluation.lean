import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointModels

/-! # Actual named terms in an independent endpoint model

The existing typed-name translation and its actual pullback recover both
primitive graphs and arbitrary translated terms. These readouts retain the
entire original input context, including partial-term definedness.
-/

universe u

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

/-- Whole structure equality transports the entire typed term-value predicate. -/
private theorem term_evaluates_heq {S : Signature.{u}} {Γ : List S.SortType} {s : S.SortType}
    (t : Term S Γ s) {A B : Structure S} (same : A = B) :
    HEq (t.Evaluates A) (t.Evaluates B) := by
  cases same
  rfl

/-- Whole structure equality also transports every original primitive graph. -/
private theorem operation_graph_heq {S : Signature.{u}} (op : Operation S)
    {A B : Structure S} (same : A = B) : HEq (A.Graph op) (B.Graph op) := by
  cases same
  rfl

/-- A typed-name translated term evaluates exactly in the actual complete named reduct. -/
theorem namedTerm_evaluates_iff {S : Signature.{u}} {T : Theory.{u}}
    (n : SignatureNames S T.signature) (C : Model T)
    {Γ : List S.SortType} {s : S.SortType} (t : Term S Γ s)
    (xs : Assignment (n.restrict C.obj).carrier Γ) (y : (n.restrict C.obj).carrier s) :
    (n.toTranslation.term t).Evaluates C.obj (xs.mapSorts n.onSort) y ↔
      t.Evaluates (n.restrict C.obj) xs y := by
  have read := (n.toInterpretation (T := T)).pullback_evaluates_iff C.obj C.property t xs y
  have values := eq_of_heq (term_evaluates_heq t
    (A := ((n.toInterpretation (T := T)).pullback.obj C).obj)
    (B := n.restrict C.obj) (n.toInterpretation_pullback_obj_restrict C))
  exact read.symm.trans (Iff.of_eq (congrFun (congrFun values xs) y))

/-- A typed-name primitive replacement retains exactly the original full primitive graph. -/
theorem namedOperation_evaluates_iff {S : Signature.{u}} {T : Theory.{u}}
    (n : SignatureNames S T.signature) (C : Model T) (op : Operation S)
    (xs : Assignment (n.restrict C.obj).carrier op.arity.inputs)
    (y : (n.restrict C.obj).carrier op.arity.output) :
    (n.toTranslation.operation op).Evaluates C.obj (xs.mapSorts n.onSort) y ↔
      (n.restrict C.obj).Graph op xs y := by
  have read := (n.toInterpretation (T := T)).pullback_graph_iff C.obj C.property op xs y
  have values := eq_of_heq (operation_graph_heq op
    (A := ((n.toInterpretation (T := T)).pullback.obj C).obj)
    (B := n.restrict C.obj) (n.toInterpretation_pullback_obj_restrict C))
  exact read.symm.trans (Iff.of_eq (congrFun (congrFun values xs) y))

end SHIGURE.SemanticChanges.LiteralMixed
