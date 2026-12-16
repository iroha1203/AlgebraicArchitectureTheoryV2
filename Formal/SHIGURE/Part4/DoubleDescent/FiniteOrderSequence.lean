import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisData

/-! # Exhaustive finite descent orders of Theorem 10.6

## Implementation notes

After the first choice, the next index belongs to its complement.
The final choice is permitted exactly when no direction remains.
The dependent list thus rules out repetitions and unfinished orders
without making any choices of a linear order on the original indices.
-/

namespace SHIGURE.Transition.FiniteOrder
open Residual
universe w u v a b k

/-- A finite sequence of distinct directions exhausting the original index type. -/
inductive Sequence : Type w → Type (w + 1) where
  /-- Empty remaining set. -/
  | done {I : Type w} (h : IsEmpty I) : Sequence I
  /-- Process one direction and then exactly its complement. -/
  | next {I : Type w} (i : I) (tail : Sequence (Rest i)) : Sequence I

end SHIGURE.Transition.FiniteOrder
