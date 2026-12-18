import Formal.SHIGURE.Part6.ObservationRevision.LinkedImpact
import Formal.SHIGURE.Part6.ObservationRevision.FiniteRevision
import Formal.SHIGURE.Part6.ObservationRevision.LocalInvariance

/-! # Applying the cone algorithm to Example 19.5

## Implementation notes

Both endpoints retain one support and change no rule. The algorithm
therefore has to compare the specified values to discover the seed.
The theorem on structural completions then applies with ζ alone. We
also test closure on the smaller seed and show why it fails.
-/

namespace SHIGURE.Observation.LinkedRecords
open Revision

/-- The finite log of the example computes the two-element cone. -/
theorem computed :
    (system 0).compute (system 1) ∅ {{0, 1}} = ({0, 1} : Finset (Fin 3)) := by
  have hc : finiteEdges (∅ : Finset (Finset (Fin 3))) = Constraint.support ''
      {c | ¬ (c ∈ (system 0).rules ↔ c ∈ (system 1).rules)} := by
    ext S
    simp [mem_finiteEdges, system]
  have ha : finiteEdges ({{0, 1}} : Finset (Finset (Fin 3))) = (system 0).edges (system 1) := by
    ext S
    simp [mem_finiteEdges, edges_eq, eq_comm]
  apply Finset.coe_injective
  rw [Endpoint.compute_eq _ _ _ _ hc ha, region_eq]
  simp

/-- The seed itself misses η and fails (19.2). The cone passes. -/
theorem closure_checks :
    ¬ Closed ((system 0).edges (system 1)) ((system 0).delta (system 1)) ∧
      Closed ((system 0).edges (system 1)) ((system 0).region (system 1)) := by
  refine ⟨?_, cone_closed⟩
  rw [edges_eq, delta_eq]
  intro h
  have he := h {0, 1} rfl ⟨0, Or.inl rfl, rfl⟩ (show 1 ∈ ({0, 1} : Set (Fin 3)) from Or.inr rfl)
  exact (by decide : (1 : Fin 3) ≠ 0) he

/-- Apply Theorem 19.4 to the actual structures in Example 19.5. -/
theorem off_cone : readZ '' (side 0).Comp = readZ '' (side 1).Comp := by
  have hw : ({2} : Set (Fin 3)) ⊆ ((system 0).region (system 1))ᶜ := by
    rw [region_eq, Set.singleton_subset_iff]
    simp
  exact completion_image_eq (side 0) (side 1) (system 0) (system 1)
    (system_local 0) (system_local 1) World.slot
    (image_eq 0) (image_eq 1) ⟨_, realizes 0 0⟩ ⟨_, realizes 1 0⟩ hw (fun x => x 2)
    (fun {_ _} h => h 2 rfl)

/-- Looking at ξ alone omits an essential input to the equality constraint. -/
theorem insufficient : ¬ DependsOn link.test ({0} : Set (Fin 3)) := by
  intro h
  let x : Fin 3 → Fin 2 := fun _ => 0
  let y : Fin 3 → Fin 2 := fun i => if i = 1 then 1 else 0
  have he := h (x := x) (y := y) (by rintro i (hi : i = 0); subst i; rfl)
  exact (by decide : (0 : Fin 2) ≠ 1) (show link.test y from he.mp (by rfl))

/-- Dropping η from the support of the same constraint violates Setting 19.3. -/
theorem not_local :
    ¬ (Endpoint.mk (X := fun _ : Fin 3 => Fin 2) {{ link with support := {0} }}
      (system 0).specified).Local :=
  fun h => insufficient (h _ rfl)

end SHIGURE.Observation.LinkedRecords
