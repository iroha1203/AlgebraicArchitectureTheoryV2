import Formal.SHIGURE.Part6.RepairObservation.Effective.Affine
import Formal.SHIGURE.Part6.RepairObservation.Plans.Decoders
import Formal.SHIGURE.Part6.RepairObservation.Linear.Static

/-! # Exact field queries for the generated procedures

## Implementation notes

Proposition 21.9, second stage. The allowed questions are the
individual rows of the input matrix. At a feasible point the two
counterexample scans check exactly the two required kernel conditions.
The proof relates the solver's generators directly to the kernel of
the actual observation, without any independent-column assumption.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith Query Query.Decision Query.Enumeration

universe r j
variable {K : Type r} [Field K] {n p q k : ℕ}
  {J : Type j} (P : Data K n p q k) (A : Matrix J (Fin n) K)

/-- Each question is a single given row of the matrix. -/
def probes (A : Matrix J (Fin n) K) (j : J) : (Fin n → K) →ₗ[K] K :=
  (LinearMap.proj j).comp A.mulVecLin

/-- The recorded value is the corresponding entry of the matrix product. -/
theorem probes_apply (j : J) (v : Fin n → K) :
    probes A j v = (A *ᵥ v) j := rfl

namespace Data

/-- The homogeneous test used by the elimination routine is exactly
the common kernel of the selected questions in the input directions. -/
theorem linear_hidden (s : Finset J) (u : Fin n → K) :
    P.Hidden (linearRows A) s u ↔ u ∈ P.N ⊓ (measurement (probes A) (s : Set J)).ker := by
  rw [Submodule.mem_inf, measurement_zero]
  simp only [Hidden, Rows.Silent, linearRows, Pi.zero_apply, zero_dvd_iff,
    Finset.mem_coe, probes_apply]

variable [DecidableEq K] [LinearOrder J] (hs : ∃ v ∈ P.F, P.E.Solvable v)
include hs in
/-- The decision scan detects sufficient lists, including the empty list. -/
theorem linear_decision (s : Finset J) :
    P.decisionFailure (fieldStrategy K) (linearRows A) s = none ↔
      Selects (observe (ask P.F (probes A)) (s : Set J)) (fun v => P.E.Decision v.val) := by
  obtain ⟨v, hv, sol⟩ := hs
  rw [P.decisionFailure_none_iff, P.E.decides_iff (F := P.F) (probes A) (translate P.N P.v₀)
    (x := ⟨v, hv⟩) sol]
  exact ⟨fun h u hu => (P.E.direction_eq_zero u).mpr (h u ((P.linear_hidden A s u).mpr hu)),
    fun h u hu => (P.E.direction_eq_zero u).mp (h ((P.linear_hidden A s u).mp hu))⟩

include hs in
/-- The numerical scan detects schedules permitting actual output vectors. -/
theorem linear_numerical (s : Finset J) :
    P.numericalFailure (fieldStrategy K) (linearRows A) s = none ↔
      Selects (observe (ask P.F (probes A)) (s : Set J)) (fun v => P.E.Valid v.val) := by
  obtain ⟨v, hv, sol⟩ := hs
  rw [P.numericalFailure_none_iff, P.E.corrects_iff (F := P.F) (probes A) (translate P.N P.v₀)
    (x := ⟨v, hv⟩) sol]
  exact ⟨fun h u hu => h u ((P.linear_hidden A s u).mpr hu),
    fun h u hu => h ((P.linear_hidden A s u).mp hu)⟩

/-- The Boolean algorithm on an input translate, including the case
when the joint system has no solution. -/
theorem field_decision :
    Decodes (ask P.F (probes A)) (fun v => P.E.Decision v.val)
      (P.decisionDecoder (fieldStrategy K) (linearRows A) (fun _ => id)) := by
  apply P.decodes_decision
  · intro j v
    change _ ∣ (A *ᵥ v.val) j - (A *ᵥ v.val) j
    rw [sub_self]
    exact dvd_zero _
  · exact P.linear_decision A

/-- The analogous executable solver for a numerical vector or failure. -/
theorem field_numerical :
    Decodes (ask P.F (probes A)) (fun v => P.E.Valid v.val)
      (P.numericalDecoder (fieldStrategy K) (linearRows A) (fun _ => id)) := by
  apply P.decodes_numerical
  · intro j v
    change _ ∣ (A *ᵥ v.val) j - (A *ᵥ v.val) j
    rw [sub_self]
    exact dvd_zero _
  · exact P.linear_numerical A

end Data
end SHIGURE.Correction.Effective
