import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSubstitution

/-! # Original total terms as Chapter 6 terms on polynomial structures

The scalar operations need no names in the original signature. Strict
bindings can be eliminated because every subterm is defined in this mode.
-/

universe u
namespace SHIGURE.PolynomialRealizations

open RealizationFamilies

variable {k : Type u} {sig : Signature.{u}} {Γ : List sig.SortType} {s : sig.SortType}

/-- Replace the bound variable, keeping every previous variable at the same typed position. -/
def arithmeticLet (p : PolynomialTerm k sig Γ s) : ArithmeticSubstitution k sig (s :: Γ) Γ
  | _, .here => p
  | _, .there i => .var i

variable [IsEmpty sig.Partial]

/-- Translate each Part I term, retaining the original total operation or quantity name. -/
def ofTotalTerm (k : Type u) :
    ∀ {Γ s}, Term sig Γ s → PolynomialTerm k sig Γ s
  | _, _, .var i => .var i
  | _, _, .app (.total f) a => .total f (fun i => ofTotalTerm k (a i.2))
  | _, _, .app (.quantity q) a => .quantity q (fun i => ofTotalTerm k (a i.2))
  | _, _, .app (.partialOp p) _ => isEmptyElim p
  | _, _, .letBind p q => substituteArithmetic (arithmeticLet (ofTotalTerm k p)) (ofTotalTerm k q)

/-- The Chapter 6 evaluator extends Part I on any original structure, including bindings. -/
theorem CarrierArithmetic.value_ofTotalTerm {A : Structure sig} (M : CarrierArithmetic k A)
    (x : Assignment A.carrier Γ) (p : Term sig Γ s) :
    M.value x (ofTotalTerm k p) = p.totalValue A x := by
  induction p with
  | var i => rfl
  | app op a ih =>
    cases op with
    | partialOp p => exact False.elim (isEmptyElim p)
    | total f =>
      rw [ofTotalTerm, value, Term.totalValue]
      apply congrArg (A.total f)
      apply Assignment.ext
      intro t i
      exact ih i x
    | quantity q =>
      rw [ofTotalTerm, value, Term.totalValue]
      apply congrArg (A.quantity q)
      apply Assignment.ext
      intro t i
      exact ih i x
  | letBind a b ia ib =>
    rw [ofTotalTerm, value_substitute, ib, Term.totalValue]
    apply congrArg (b.totalValue A)
    apply Assignment.ext
    intro t i
    cases i with
    | here => exact ia x
    | there i => rfl

end SHIGURE.PolynomialRealizations
