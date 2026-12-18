import Mathlib.Data.Set.Finite.Basic
import Formal.SHIGURE.Part4.Ariadne.PieceCoordinates

/-! # Finite rows of a linear state change in Construction 13.4

## Implementation notes

An additive map on each row includes the underlying map of a
module-linear equation. This keeps the same integer coefficients as
the relative complex and imposes no bound on the number of equations.
-/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open Ariadne.Piece
namespace Equations
variable {I : Type u} {J : Type v} {A : I → Type w} {B : J → Type t}
  [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)]

/-- Each output is an additive function of finitely many variables. -/
structure Rows (A : I → Type w) (B : J → Type t)
    [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)] where
  /-- The variables referenced by an equation. -/
  reads : J → Set I
  /-- Only individual rows are required to have finite support. -/
  finite : ∀ j, (reads j).Finite
  /-- The preservation law on the referenced coordinates. -/
  run : ∀ j, Values A (reads j) →+ B j

/-- Stages keep whole equations with all their arguments. -/
structure Schedule (L : Rows A B) where
  /-- Variable indices at each stage. -/
  vars : ℕ → Set I
  /-- Equation indices at each stage. -/
  eqs : ℕ → Set J
  /-- Variables accumulate. -/
  inc : Monotone vars
  /-- Equations accumulate. -/
  more : Monotone eqs
  /-- No variable is lost. -/
  seen : ∀ i, ∃ n, i ∈ vars n
  /-- No equation is lost. -/
  tested : ∀ j, ∃ n, j ∈ eqs n
  /-- Evaluation is defined at every stage that includes the equation. -/
  ready : ∀ n, ∀ j ∈ eqs n, L.reads j ⊆ vars n

end Equations

end SHIGURE.Exhaustion
