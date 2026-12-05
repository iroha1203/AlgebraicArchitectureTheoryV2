import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputs
import Formal.SHIGURE.Part2.MinimalScheme.HomBundle

/-! # Finite local freeness of actual polynomial inputs

The finite direct sum is indexed by the original typed variable positions.
The existing finite-coproduct theorems provide local freeness and add the
prescribed carrier ranks, retaining repeated positions and empty contexts.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SchemeDescent

variable {X : Scheme.{u}} {S : Type u}

/-- The input module remains finite locally free, including the empty input. -/
theorem polynomialInputModule_finiteLocallyFree (E : S → X.Modules) (Γ : List S)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E s)) :
    IsFiniteLocallyFreeModule (polynomialInputModule E Γ) :=
  MinimalScheme.coproduct_finiteLocallyFree _ (fun v => hE v.1)

/-- The sum of the argument ranks is the rank of the actual input module. -/
theorem polynomialInputModule_rank (E : S → X.Modules) (Γ : List S) (n : S → ℕ)
    (hE : ∀ s, IsFiniteLocallyFreeOfRank (E s) (n s)) :
    IsFiniteLocallyFreeOfRank (polynomialInputModule E Γ)
      (∑ v : (Σ s, Var Γ s), n v.1) := by
  classical
  exact MinimalScheme.coproduct_finiteLocallyFreeOfRank _ _ (fun v => hE v.1)

end SHIGURE.PolynomialRealizations
