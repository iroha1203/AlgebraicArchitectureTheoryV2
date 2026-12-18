import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPairTest
import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.AffineProtocolFiniteFragmentSolutions

/-! # Finite equations and terminal coordinates in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Exhaustion.Equations
open Exhaustion.Equations.Protocol SemanticChanges.AffineProtocol.FiniteFragment
namespace Prefix
variable (n : ℕ)

/-- The first n+1 variables mapped to the n visible equations. -/
abbrev matrix := localMap (prefixStage ℤ) n

/-- A value of the visible equations, extended to use the backward
recursion of Example 7.11. No later equation can affect the result. -/
def extend (b : (prefixStage ℤ).eqs n → ℤ) (i : ℕ) : ℤ := by
  classical
  exact if h : i ∈ (prefixStage ℤ).eqs n then b ⟨i,h⟩ else 0

/-- Solve the actual finite cochain equation with arbitrary last value. -/
def solve (b : (prefixStage ℤ).eqs n → ℤ) (t : ℤ) :
    (prefixStage ℤ).vars n → ℤ :=
  fun i => backwardSequence (fun _ => 0) (extend n b) n t
    ⟨i.val,Nat.lt_succ_of_le i.property⟩

/-- The last entry is the freely chosen one, including for n = 0. -/
theorem solve_last (b : (prefixStage ℤ).eqs n → ℤ) (t : ℤ) :
    solve n b t ⟨n,Nat.le_refl n⟩ = t :=
  backwardSequence_terminal _ _ _ _

/-- Every integer row vector is hit by the finite differential. -/
theorem solve_eq (b : (prefixStage ℤ).eqs n → ℤ) (t : ℤ) :
    matrix n (solve n b t) = b := by
  funext i
  have h := backwardSequence_solution (fun _ => 0) (extend n b) n t
    ⟨i.val,(visible ℤ i.val n).mp i.property⟩
  exact h.trans ((sub_zero _).trans (by
    change extend n b i.val = b i
    rw [extend,dif_pos i.property]))

/-- Finite-stage surjectivity uses no divisibility over the integers. -/
theorem onto : Function.Surjective (matrix n) :=
  fun b => ⟨solve n b 0,solve_eq n b 0⟩

end Prefix

end SHIGURE.Protocol
