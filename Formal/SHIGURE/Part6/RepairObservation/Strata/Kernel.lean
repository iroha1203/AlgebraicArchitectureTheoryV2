import Formal.SHIGURE.Part6.RepairObservation.Strata.Input
import Formal.SHIGURE.Part6.RepairObservation.Strata.Fiber

/-! # The two hidden-direction tests in terms of ranks

## Implementation notes

These equivalences apply to the kernel conditions themselves, independent
of the existence of a soluble input. The decision condition uses the
quotient by the image of the selected differential, so it only requires
the existence of a correction for the observed displacement.
-/

noncomputable section

namespace SHIGURE.RepairCharts.Equations

open Matrix Query Query.Decision

variable {I N P H Ω J : Type*} {D : J → Type*}
  {k : Type*} [Field k] [Fintype N] [Fintype H]
  (E : Equations k I N P H Ω) (row : ∀ j, D j → Ω)
  (s : Set J)

/-- The decision kernel condition of Theorem 21.4, with the projection
calculation for the matrix K of (21.10). -/
theorem decision_kernel_rank :
    E.L.mulVecLin.ker ⊓ (Correction.measurement (E.question row) s).ker ≤
        E.problem.direction.ker ↔
      (E.bundle row s).K.rank = E.D.rank + (E.bundle row s).Q.rank := by
  refine Iff.trans ?_ (E.bundle row s).decision_iff
  constructor
  · intro h w hl ho
    have hw := h (show w ∈ E.L.mulVecLin.ker ⊓
      (Correction.measurement (E.question row) s).ker from
        ⟨hl, (E.measurement_iff row s w).mpr ho⟩)
    exact (E.problem.direction_eq_zero w).mp hw
  · intro h w hw
    apply (E.problem.direction_eq_zero w).mpr
    exact h w hw.1 ((E.measurement_iff row s w).mp hw.2)

/-- The numerical kernel condition of Theorem 21.4, using the actual
matrix obtained by appending B to the selected observations. -/
theorem numerical_kernel_rank :
    E.L.mulVecLin.ker ⊓ (Correction.measurement (E.question row) s).ker ≤
        E.problem.B.ker ↔
      (fromRows (E.bundle row s).Q E.B).rank = (E.bundle row s).Q.rank := by
  refine Iff.trans ?_ (E.bundle row s).numerical_iff
  constructor
  · intro h w hl ho
    exact h (show w ∈ E.L.mulVecLin.ker ⊓
      (Correction.measurement (E.question row) s).ker from
        ⟨hl, (E.measurement_iff row s w).mpr ho⟩)
  · intro h w hw
    exact h w hw.1 ((E.measurement_iff row s w).mp hw.2)

/-- In the soluble branch the decision ranks test the actual predicate
of having a single valid decision on every attained observation fiber. -/
theorem decides_rank (h : E.Feasible) :
    Selects (observe (E.ask row) s) E.decision ↔
      (E.bundle row s).K.rank = E.D.rank + (E.bundle row s).Q.rank := by
  obtain ⟨x, hx⟩ := h
  exact (E.problem.decides_iff (E.question row) E.shape hx s).trans
    (E.decision_kernel_rank row s)

/-- In the soluble branch the numerical ranks test a common correction
or an actual impossibility output on each attained observation fiber. -/
theorem corrects_rank (h : E.Feasible) :
    Selects (observe (E.ask row) s) E.numerical ↔
      (fromRows (E.bundle row s).Q E.B).rank = (E.bundle row s).Q.rank := by
  obtain ⟨x, hx⟩ := h
  exact (E.problem.corrects_iff (E.question row) E.shape hx s).trans
    (E.numerical_kernel_rank row s)

end SHIGURE.RepairCharts.Equations
