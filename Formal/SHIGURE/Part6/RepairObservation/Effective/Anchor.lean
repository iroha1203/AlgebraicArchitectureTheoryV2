import Formal.SHIGURE.Part6.RepairObservation.Effective.Reference
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Solve

/-! # Finding an anchor or proving uniform infeasibility

Proposition 21.9 and Theorem 21.25, computation of a reference input.

## Implementation notes

The same equation is solved by Lemma 19.6 over the field and by
Lemma 21.24 over the integers. Failure here means that the nonempty
input translate has no solvable point. Emptiness of a known-information
fiber is tested earlier, when forming that translate.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith
universe r
variable {R : Type r} [CommRing R] [IsDomain R] [DecidableEq R]
variable {n p q k : ℕ} (P : Data R n p q k) (σ : Strategy R)

/-- Compute an input and a valid correction simultaneously. -/
def anchor : Option ((Fin n → R) × (Fin p → R)) :=
  ((σ.reduce P.joint).solve (P.target P.v₀)).map P.restore

/-- No anchor is returned exactly when no input admits a correction. -/
theorem anchor_none_iff : P.anchor σ = none ↔ ¬ ∃ v ∈ P.F, P.E.Solvable v := by
  rw [anchor, Option.map_eq_none_iff, Form.solve_none_iff, joint_exists_iff]

/-- The returned pair satisfies both original constraints. -/
theorem anchor_some {a} (h : P.anchor σ = some a) :
    a.1 ∈ P.F ∧ P.E.D a.2 = P.E.rhs a.1 := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨P.point_mem _, (P.joint_iff x).mp ((σ.reduce _).solve_some _ hx)⟩

/-- A successful run yields an actual solvable anchor. -/
theorem anchor_solvable {a} (h : P.anchor σ = some a) : P.E.Solvable a.1 :=
  ⟨a.2, (P.anchor_some σ h).2⟩

/-- If a solvable input exists, the search gives a concrete result. -/
theorem anchor_exists_iff : (∃ a, P.anchor σ = some a) ↔ ∃ v ∈ P.F, P.E.Solvable v := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨_, (P.anchor_some σ h).1, P.anchor_solvable σ h⟩
  · intro h
    cases ha : P.anchor σ with
    | none => exact ((P.anchor_none_iff σ).mp ha h).elim
    | some a => exact ⟨a, rfl⟩

/-- Negative and failure replies need no observation after this failure. -/
theorem uniform_failure (h : P.anchor σ = none) (v) (hv : v ∈ P.F) :
    P.E.Decision v false ∧ P.E.Valid v none := by
  have hn : ¬ P.E.Solvable v := fun e => (P.anchor_none_iff σ).mp h ⟨v, hv, e⟩
  exact ⟨(P.E.decide_false v).mpr hn, hn⟩

end SHIGURE.Correction.Effective.Data
