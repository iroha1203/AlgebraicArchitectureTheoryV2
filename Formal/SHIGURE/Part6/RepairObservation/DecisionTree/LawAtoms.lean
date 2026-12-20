import Formal.SHIGURE.Part1.Laws

/-! # Finite primitive tables for the input to a decision tree

Setting 21.19, atom evaluation.

## Implementation notes

The interpretations are the actual structures of Chapter 1. The
additional data are finite carrier tables, scalar equality, and the
membership tests in a relation or a partial domain. In particular, the
domain test precedes application of a partial operation. No interpretation
of a compound formula or decision about a law is supplied.
-/

namespace SHIGURE.Query.DecisionTree

universe u
variable {σ : Signature.{u}} {M : Structure σ}

/-- Finite data for evaluating primitive symbols at a candidate. -/
@[ext]
structure PrimitiveTable (M : Structure σ) where
  /-- Enumerated values of each sort, possibly with repetitions. -/
  values : ∀ s, List (M.carrier s)
  /-- Effective equality on each carrier. -/
  equal : ∀ s, DecidableEq (M.carrier s)
  /-- Membership in each primitive relation. -/
  relation : ∀ r, DecidablePred (· ∈ M.relation r)
  /-- Membership in each primitive partial domain. -/
  domain : ∀ p, DecidablePred (· ∈ M.partialDomain p)

namespace PrimitiveTable

variable (T : PrimitiveTable M)

/-- Evaluate a primitive graph, including the definedness check. -/
def graph : (op : Operation σ) → Assignment M.carrier op.arity.inputs →
    M.carrier op.arity.output → Bool
  | .total f, xs, y => @decide (M.total f xs = y) (T.equal _ _ _)
  | .quantity q, xs, y => @decide (M.quantity q xs = y) (T.equal _ _ _)
  | .partialOp p, xs, y =>
    letI := T.domain p xs
    if h : xs ∈ M.partialDomain p then
      @decide (M.partialValue p ⟨xs, h⟩ = y) (T.equal _ _ _)
    else false

/-- The graph check agrees with the primitive operation graph of §1.2,
which occurs in the value graph of a compound term in (1.3). -/
theorem graph_iff (op : Operation σ) (xs : Assignment M.carrier op.arity.inputs)
    (y : M.carrier op.arity.output) :
    T.graph op xs y = true ↔ M.Graph op xs y := by
  letI : ∀ s, DecidableEq (M.carrier s) := T.equal
  cases op with
  | total f => exact decide_eq_true_iff.trans (M.graph_total_iff f xs y).symm
  | quantity q => exact decide_eq_true_iff.trans (M.graph_quantity_iff q xs y).symm
  | partialOp p =>
    rw [M.graph_partial_iff, graph]
    split
    · rename_i h
      exact ⟨fun e => ⟨h, of_decide_eq_true e⟩, fun ⟨_, e⟩ => decide_eq_true e⟩
    · rename_i h
      exact iff_of_false (by decide) (fun ⟨h', _⟩ => h h')

variable {Γ : List σ.SortType}

/-- Test one atom on a typed assignment of its free variables. -/
def atom (a : Atomic σ Γ) (e : Assignment M.carrier Γ) : Bool :=
  match a with
  | .eq x y => @decide (e x = e y) (T.equal _ _ _)
  | .rel r vs => @decide _ (T.relation r (e.pull vs))
  | .domain p vs => @decide _ (T.domain p (e.pull vs))
  | .graph op vs y => T.graph op (e.pull vs) (e y)

/-- Every atomic test evaluates the exact interpretation of Chapter 1. -/
theorem atom_iff (a : Atomic σ Γ) (e : Assignment M.carrier Γ) :
    T.atom a e = true ↔ a.Holds M e := by
  cases a with
  | eq x y => exact @decide_eq_true_iff (e x = e y) (T.equal _ _ _)
  | rel r vs => exact @decide_eq_true_iff _ (T.relation r (e.pull vs))
  | domain p vs => exact @decide_eq_true_iff _ (T.domain p (e.pull vs))
  | graph op vs y => exact T.graph_iff op (e.pull vs) (e y)

end PrimitiveTable
end SHIGURE.Query.DecisionTree
