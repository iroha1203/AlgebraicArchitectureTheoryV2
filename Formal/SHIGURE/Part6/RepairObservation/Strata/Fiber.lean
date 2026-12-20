import Formal.SHIGURE.Part6.RepairObservation.Charts.Blocks
import Formal.SHIGURE.Part6.RepairObservation.Strata.Problem

/-! # Actual observations and the common kernel in (21.11)

## Implementation notes

Flattening the dependent family of answers to a single column uses the
original row identifiers. This identifies exactly which inputs have the
same replies. The linear kernel calculation uses the same identifiers,
so repeating a coordinate never creates a new question.
-/

noncomputable section

namespace SHIGURE.RepairCharts.Equations

open Matrix Query Query.Decision

variable {I N P H Ω J : Type*} {D : J → Type*}
  {R : Type*} [CommRing R] [Fintype N] (E : Equations R I N P H Ω)
  (row : ∀ j, D j → Ω) (s : Set J)

/-- The observed history agrees on a set of names exactly when the
corresponding columns of replies in (21.9) agree. -/
theorem observe_iff (x y : E.inputs) :
    observe (E.ask row) s x = observe (E.ask row) s y ↔
      (E.bundle row s).O *ᵥ x.val = (E.bundle row s).O *ᵥ y.val := by
  constructor
  · intro h
    funext p
    exact congrFun (congrFun h p.1) p.2
  · intro h
    funext j d
    exact congrFun h ⟨j, d⟩

/-- Rows invisible to all selected questions are precisely the directions
killed by the single observation matrix. -/
theorem measurement_iff (w : N → R) :
    w ∈ (Correction.measurement (E.question row) s).ker ↔
      (E.bundle row s).O *ᵥ w = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    funext p
    exact congrFun (congrFun h p.1) p.2
  · intro h
    funext j d
    exact congrFun h ⟨j, d⟩

/-- The hidden directions for the original adaptive problem have exactly
the kernel of the block Q in (21.10). -/
theorem hidden_eq :
    E.L.mulVecLin.ker ⊓ (Correction.measurement (E.question row) s).ker =
      (E.bundle row s).Q.mulVecLin.ker := by
  ext w
  rw [Submodule.mem_inf, E.measurement_iff, LinearMap.mem_ker, LinearMap.mem_ker]
  exact ((E.bundle row s).Q_zero w).symm

/-- The difference of two actual known inputs is in the block kernel
exactly when their replies coincide. -/
theorem same_iff (x y : E.inputs) :
    observe (E.ask row) s x = observe (E.ask row) s y ↔
      x.val - y.val ∈ (E.bundle row s).Q.mulVecLin.ker := by
  rw [E.observe_iff, ← E.hidden_eq, Submodule.mem_inf, E.measurement_iff,
    Matrix.mulVec_sub, sub_eq_zero, and_iff_right ((E.shape y _).mp x.property)]

end SHIGURE.RepairCharts.Equations
