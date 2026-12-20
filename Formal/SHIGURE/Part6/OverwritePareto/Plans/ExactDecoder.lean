import Formal.SHIGURE.Part6.OverwritePareto.Plans.ExactRows

/-! # Representative and decoder from exact questions

Theorem 21.34, execution over an effective field.

## Implementation notes

Solve for the parameters at the selected values, then return to
the original coordinates before calculating an overwrite. The
representative need not agree with the one computed using slack
variables. Its right hand side is forced by the kernel test.
The two algorithms accept exactly the same schedules.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith Query Query.Decision Query.Enumeration

universe u j
variable {K : Type u} [Field K] {n p q k : ℕ} {J : Type j} [LinearOrder J]
  (P : Data K n p q k) (A : Matrix J (Fin n) K) (S : Finset J) (y : J → K)

/-- The reduced equations ask for the given reply on every selected row. -/
theorem exactMatrix_iff (t : Fin k → K) :
    P.exactMatrix A S *ᵥ t = P.values (linearRows A) S y ↔
      (linearRows A).Matches S y (P.point t) := by
  rw [exactMatrix_eq, ← Matrix.mulVec_mulVec, values, eq_sub_iff_add_eq, add_comm,
    ← Matrix.mulVec_add, ← point_eq, Rows.matrix_mulVec, funext_iff,
    Rows.matches_exact _ _ (fun _ _ => rfl)]
  exact Rows.forall_iff S (fun j => (A *ᵥ P.point t) j = y j)

variable [DecidableEq K]

/-- Solve the selected equations without auxiliary variables and then
solve the original repair equation at the representative. -/
def exactOutput : Option (Fin p → K) :=
  let r := (fieldStrategy K).reduce (P.exactMatrix A S)
  (r.solve (P.values (linearRows A) S y)).bind fun t =>
    P.correct (fieldStrategy K) (P.point t)

/-- A representative recovered from a realizable reply always gives
a valid answer at the true input when the test passes. -/
theorem exactOutput_valid (h : P.exactDirection A S = none)
    {v} (hv : v ∈ P.F) (hy : (linearRows A).Matches S y v) :
    P.E.Valid v (P.exactOutput A S y) := by
  let r := (fieldStrategy K).reduce (P.exactMatrix A S)
  have sol : ∃ t, P.exactMatrix A S *ᵥ t = P.values (linearRows A) S y := by
    obtain ⟨t, rfl⟩ := (P.mem_F_iff v).mp hv
    exact ⟨t, (P.exactMatrix_iff A S y t).mpr hy⟩
  change P.E.Valid v ((r.solve (P.values (linearRows A) S y)).bind
    fun t => P.correct (fieldStrategy K) (P.point t))
  cases e : r.solve (P.values (linearRows A) S y) with
  | none => exact ((r.solve_none_iff _).mp e sol).elim
  | some t =>
    have ht := (P.exactMatrix_iff A S y t).mp (r.solve_some _ e)
    have he : P.E.rhs (P.point t) = P.E.rhs v := by
      rw [← sub_eq_zero, P.E.rhs_sub]
      exact (P.exactDirection_none_iff A S).mp h _
        (P.hidden_sub (linearRows A) S (P.point_mem t) hv ht hy)
    exact (P.E.valid_congr he _).mp (P.correct_valid (fieldStrategy K) (P.point t))

/-- Numerical decoder specialized to exact field queries. -/
def exactDecoder : Decoder (fun _ : J => K) (Option (Fin p → K)) :=
  fromScan (P.anchor (fieldStrategy K)) none (fun s => P.exactDirection A s)
    fun s h => P.exactOutput A s (replies (fun _ => id) h)

/-- Complete schedule test and correct execution on every realizable history. -/
theorem exactDecoder_spec :
    Decodes (ask P.F (probes A)) (fun v => P.E.Valid v.val) (P.exactDecoder A) := by
  apply decodes_fromScan
  · exact fun h v => (P.uniform_failure (fieldStrategy K) h v.val v.property).2
  · intro a h s
    rw [P.exactDirection_none_iff, ← P.numericalFailure_none_iff (fieldStrategy K)]
    exact P.linear_numerical A ((P.anchor_exists_iff _).mp ⟨a, h⟩) s
  · intro js h v
    apply P.exactOutput_valid A _ _ h v.property
    apply P.matches_record
    intro j w
    change _ ∣ (A *ᵥ w.val) j - (A *ᵥ w.val) j
    rw [sub_self]
    exact dvd_zero _

/-- Rejections have the same counterexample computation as in Proposition 21.9. -/
theorem exactDecoder_none_iff (js : List J) :
    P.exactDecoder A js = none ↔
      P.numericalDecoder (fieldStrategy K) (linearRows A) (fun _ => id) js = none :=
  ((P.exactDecoder_spec A).none_iff js).trans ((P.field_numerical A).none_iff js).symm

end SHIGURE.Correction.Effective.Data
