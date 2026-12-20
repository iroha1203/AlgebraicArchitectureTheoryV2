import Formal.SHIGURE.Part6.OverwritePareto.Plans.Failure
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Field
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Integer

/-! # Recovering the rejected observations in the original coordinates

## Implementation notes

The negative result of Theorem 21.34 lists one rejected test per
scope. Apply these equivalences to each test, including when the
list of available observations is empty. This also certifies refusal
at any intermediate schedule, with exact values or signed moduli.
-/

namespace SHIGURE.Overwrite.Pareto

open Correction.Effective Matrix Smith

universe r j u
variable {S : Type u} {J : Type j} [LinearOrder J] {n l k : ℕ} {p m : S → ℕ}

section Field

variable {K : Type r} [Field K] [DecidableEq K] (L : Smith.System K l n k)
  (D : ∀ s, Mat K (m s) (p s)) (B : ∀ s, Mat K (m s) n)
  (b : ∀ s, Fin (m s) → K) (A : Matrix J (Fin n) K)

/-- The procedure over a field computes two inputs in the same
observation fiber exactly on failure. -/
theorem fieldSolver_reject_iff (s : S) (js : List J) :
    fieldSolver L D B b A s js = none ↔
      ∃ x y, failureData L (D s) (B s) (b s) (fieldStrategy K) (linearRows A) js =
          some (x, y) ∧
        x ∈ domain L ∧ y ∈ domain L ∧ (∀ j ∈ js, (A *ᵥ x) j = (A *ᵥ y) j) ∧
        ¬ ∃ z, (equation (D s) (B s) (b s)).Valid x z ∧
          (equation (D s) (B s) (b s)).Valid y z := by
  have eq : fieldSolver L D B b A s js = none ↔
      ∃ x y, failureData L (D s) (B s) (b s) (fieldStrategy K) (linearRows A) js =
        some (x, y) := by
    cases ha : L.solve (fieldStrategy K) with
    | none =>
      rw [fieldSolver_of_none L D B b A ha,
        failureData_empty L (D s) (B s) (b s) _ (linearRows A) js ha]
      simp
    | some a =>
      rw [fieldSolver_of_some L D B b A ha, Data.exactDecoder_none_iff]
      exact (failureData_iff L (D s) (B s) (b s) (fieldStrategy K) (linearRows A)
        js (fun _ => id) ha).symm
  rw [eq]
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨hx, hy, same, _, no⟩ := failureData_some _ _ _ _ _ _ _ h
    have e := ((linearRows A).matches_exact _ (fun _ _ => rfl) _ _).mp same
    exact ⟨x, y, h, hx, hy, fun j hj => (e j (List.mem_toFinset.mpr hj)).symm, no⟩
  · rintro ⟨x, y, h, _⟩
    exact ⟨x, y, h⟩

end Field

variable (L : Smith.System ℤ l n k)
  (D : ∀ s, Mat ℤ (m s) (p s)) (B : ∀ s, Mat ℤ (m s) n)
  (b : ∀ s, Fin (m s) → ℤ) (O : Rows ℤ J n)

/-- Over the integers the actual replies to every chosen exact or
residue question agree at the two returned inputs. -/
theorem integerSolver_reject_iff (s : S) (js : List J) :
    integerSolver L D B b O s js = none ↔
      ∃ x y, failureData L (D s) (B s) (b s) integerStrategy O js = some (x, y) ∧
        x ∈ domain L ∧ y ∈ domain L ∧ (∀ j ∈ js, O.ask j x = O.ask j y) ∧
        ¬ ∃ z, (equation (D s) (B s) (b s)).Valid x z ∧
          (equation (D s) (B s) (b s)).Valid y z := by
  have eq : integerSolver L D B b O s js = none ↔
      ∃ x y, failureData L (D s) (B s) (b s) integerStrategy O js = some (x, y) := by
    cases ha : L.solve integerStrategy with
    | none =>
      rw [integerSolver_of_none L D B b O ha,
        failureData_empty L (D s) (B s) (b s) _ O js ha]
      simp
    | some a =>
      rw [integerSolver_of_some L D B b O ha, Data.integerNumerical_eq]
      exact (failureData_iff L (D s) (B s) (b s) integerStrategy O js O.liftAnswer ha).symm
  rw [eq]
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨hx, hy, same, _, no⟩ := failureData_some _ _ _ _ _ _ _ h
    refine ⟨x, y, h, hx, hy, ?_, no⟩
    intro j hj
    exact ((O.ask_cast_iff j y ((O.A *ᵥ x) j)).mpr (same j (List.mem_toFinset.mpr hj))).symm
  · rintro ⟨x, y, h, _⟩
    exact ⟨x, y, h⟩

end SHIGURE.Overwrite.Pareto
