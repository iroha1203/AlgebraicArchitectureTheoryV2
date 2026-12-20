import Formal.SHIGURE.Part6.OverwritePareto.Plans.Family
import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Feasible
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Decoders

/-! # Designated overwrites with integer and residue questions

Theorem 21.34, first class of inputs.

## Implementation notes

We retain the original replies, which may have different moduli.
An exact signed integer row uses modulus zero. The affine lattice may
have redundant generators. Theorem 21.25 tests the numerical kernel
and lifts the realized answers on that lattice.
-/

namespace SHIGURE.Overwrite.Pareto

open Correction.Effective Matrix Smith Query Query.Decision Query.Enumeration

universe r j u
variable {S : Type u} {J : Type j} [LinearOrder J] {n l k : ℕ} {p m : S → ℕ}
  (L : Smith.System ℤ l n k)
  (D : ∀ s, Mat ℤ (m s) (p s)) (B : ∀ s, Mat ℤ (m s) n)
  (b : ∀ s, Fin (m s) → ℤ) (O : Rows ℤ J n)

/-- The solver for arbitrary prescribed overwrite matrices, with a
separate output dimension allowed at each scope. -/
def integerSolver : Solver O.Answer (fun s => Option (Fin (p s) → ℤ)) :=
  match L.solve integerStrategy with
  | none => fun _ => constant _ none
  | some v₀ => fun s =>
      (atPoint L (D s) (B s) (b s) integerStrategy v₀).integerNumerical O

/-- An inconsistent integer input system gives a constant alternative
on every schedule. -/
theorem integerSolver_of_none (h : L.solve integerStrategy = none) (s : S) (js : List J) :
    integerSolver L D B b O s js = some (fun _ => some none) := by
  rw [integerSolver, h]
  rfl

/-- On a nonempty lattice the decoder reads both exact and modular replies. -/
theorem integerSolver_of_some {a} (h : L.solve integerStrategy = some a) (s : S) :
    integerSolver L D B b O s = (atPoint L (D s) (B s) (b s) integerStrategy a).integerNumerical O := by
  rw [integerSolver, h]

/-- Each scope and schedule satisfies the decision and construction
requirements for (21.22), on the original constrained family. -/
theorem integerSolver_spec :
    Solves (fun j (v : domain L) => O.ask j v.val)
      (fun s v => (equation (D s) (B s) (b s)).Valid v.val) (integerSolver L D B b O) := by
  have per (s : S) :
      Decodes (fun j (v : domain L) => O.ask j v.val)
        (fun v => (equation (D s) (B s) (b s)).Valid v.val)
        (integerSolver L D B b O s) := by
    unfold integerSolver
    cases h : L.solve integerStrategy with
    | none =>
      apply decodes_constant
      exact fun v => ((L.solve_none_iff _).mp h ⟨v.val, v.property⟩).elim
    | some v₀ =>
      rw [← atPoint_family L (D s) (B s) (b s) _ h,
        ← atPoint_equation L (D s) (B s) (b s) integerStrategy v₀]
      exact (atPoint L (D s) (B s) (b s) integerStrategy v₀).integer_numerical O
  exact ⟨fun s => (per s).none_iff, fun s => (per s).sound⟩

/-- On an empty input family, no queries are needed for this scope. -/
theorem integerSolver_empty (h : domain L = ∅) (s : S) :
    integerSolver L D B b O s [] = some (fun _ => some none) :=
  integerSolver_of_none L D B b O ((empty_domain_iff L integerStrategy).mpr h) s []

end SHIGURE.Overwrite.Pareto
