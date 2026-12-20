import Formal.SHIGURE.Part6.OverwritePareto.Plans.Family
import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Feasible
import Formal.SHIGURE.Part6.OverwritePareto.Plans.ExactDecoder

/-! # Designated overwrites over an effective field

Theorem 21.34, first class of inputs.

## Implementation notes

The list of queries indexes rows of one common matrix. We first
solve the known constraints. On a nonempty family, Proposition 21.9
then computes an anchor, checks all hidden directions and generates
the numerical decoder on the selected observations. The exact
rows need only the original input parameters, even for a redundant
generating family.
-/

namespace SHIGURE.Overwrite.Pareto

open Correction.Effective Matrix Smith Query Query.Decision Query.Enumeration

universe r j u
variable {S : Type u} {J : Type j} [LinearOrder J] {n l k : ℕ} {p m : S → ℕ}
  {K : Type r} [Field K] [DecidableEq K] (L : Smith.System K l n k)
  (D : ∀ s, Mat K (m s) (p s)) (B : ∀ s, Mat K (m s) n)
  (b : ∀ s, Fin (m s) → K) (A : Matrix J (Fin n) K)

/-- The solver for arbitrary prescribed overwrite matrices, with a
separate output dimension allowed at each scope. -/
def fieldSolver : Solver (fun _ : J => K) (fun s => Option (Fin (p s) → K)) :=
  match L.solve (fieldStrategy K) with
  | none => fun _ => constant _ none
  | some v₀ => fun s =>
      (atPoint L (D s) (B s) (b s) (fieldStrategy K) v₀).exactDecoder A

/-- An inconsistent input system gives the same plan on any schedule. -/
theorem fieldSolver_of_none (h : L.solve (fieldStrategy K) = none) (s : S) (js : List J) :
    fieldSolver L D B b A s js = some (fun _ => some none) := by
  rw [fieldSolver, h]
  rfl

/-- With one admissible point, each scope runs its own numerical decoder. -/
theorem fieldSolver_of_some {a} (h : L.solve (fieldStrategy K) = some a) (s : S) :
    fieldSolver L D B b A s =
      (atPoint L (D s) (B s) (b s) (fieldStrategy K) a).exactDecoder A := by
  rw [fieldSolver, h]

/-- Each scope and schedule satisfies the decision and construction
requirements for (21.22), on the original constrained family. -/
theorem fieldSolver_spec :
    Solves (Correction.ask (domain L) (probes A))
      (fun s v => (equation (D s) (B s) (b s)).Valid v.val) (fieldSolver L D B b A) := by
  have per (s : S) :
      Decodes (Correction.ask (domain L) (probes A))
        (fun v => (equation (D s) (B s) (b s)).Valid v.val)
        (fieldSolver L D B b A s) := by
    unfold fieldSolver
    cases h : L.solve (fieldStrategy K) with
    | none =>
      apply decodes_constant
      exact fun v => ((L.solve_none_iff _).mp h ⟨v.val, v.property⟩).elim
    | some v₀ =>
      rw [← atPoint_family L (D s) (B s) (b s) _ h,
        ← atPoint_equation L (D s) (B s) (b s) (fieldStrategy K) v₀]
      exact (atPoint L (D s) (B s) (b s) (fieldStrategy K) v₀).exactDecoder_spec A
  exact ⟨fun s => (per s).none_iff, fun s => (per s).sound⟩

/-- On an empty input family, no queries are needed for this scope. -/
theorem fieldSolver_empty (h : domain L = ∅) (s : S) :
    fieldSolver L D B b A s [] = some (fun _ => some none) :=
  fieldSolver_of_none L D B b A ((empty_domain_iff L (fieldStrategy K)).mpr h) s []

end SHIGURE.Overwrite.Pareto
