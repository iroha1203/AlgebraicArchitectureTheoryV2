import Mathlib.Data.Fintype.Sigma

/-! # Finite typed polynomial terms shared by Chapters 7 and 8

Each argument occurrence has its own sort and coordinate block. Terms retain their
output sort through composition of primitive operations and linear arrows.
-/

universe u
namespace SHIGURE.SemanticChanges

/-- A typed finite arity, including arity zero. -/
structure PolynomialArity (SType : Type u) where
  length : ℕ
  input : Fin length → SType
  output : SType

/-- Every input occurrence has its own independent coordinate block. -/
abbrev PolynomialArity.Coordinates {SType : Type u} (a : PolynomialArity SType)
    (rank : SType → ℕ) := Σ i : Fin a.length, Fin (rank (a.input i))

/-- The finite typed primitive maps and linear state arrows of Proposition 7.9. -/
structure PolynomialChangeShape where
  sortCount : ℕ
  rank : Fin sortCount → ℕ
  primitiveCount : ℕ
  primitiveArity : Fin primitiveCount → PolynomialArity (Fin sortCount)
  degree : Fin primitiveCount → ℕ
  arrowCount : ℕ
  source : Fin arrowCount → Fin sortCount
  target : Fin arrowCount → Fin sortCount
  fixedSort : Fin sortCount → Prop

namespace PolynomialChangeShape

/-- Coordinates remember their primitive input occurrence and sort. -/
abbrev Input (D : PolynomialChangeShape) (f : Fin D.primitiveCount) :=
  (D.primitiveArity f).Coordinates D.rank

/-- Typed terms include every original primitive and every linear state arrow.
A Law can therefore express model equations and translated preservation equations. -/
inductive Term (D : PolynomialChangeShape) (k : Type u) {q : ℕ}
    (Γ : Fin q → Fin D.sortCount) : Fin D.sortCount → Type u
  | variable (i : Fin q) : Term D k Γ (Γ i)
  | primitive (f : Fin D.primitiveCount)
      (args : ∀ i, Term D k Γ ((D.primitiveArity f).input i)) :
      Term D k Γ (D.primitiveArity f).output
  | arrow (e : Fin D.arrowCount) : Term D k Γ (D.source e) → Term D k Γ (D.target e)
  | zero (s) : Term D k Γ s
  | add {s} : Term D k Γ s → Term D k Γ s → Term D k Γ s
  | smul {s} : k → Term D k Γ s → Term D k Γ s

end PolynomialChangeShape

end SHIGURE.SemanticChanges
