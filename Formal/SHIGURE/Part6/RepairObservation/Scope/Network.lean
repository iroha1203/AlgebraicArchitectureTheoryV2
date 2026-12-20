import Formal.SHIGURE.Part6.RepairObservation.Scope.Inclusion
import Formal.SHIGURE.Part6.RepairObservation.Scope.Matrix
import Formal.SHIGURE.Part6.RepairObservation.Strata.Network

/-! # Scope expansion in the generated finite affine network

## Implementation notes

The permitted coordinates in (21.9) are actual edge names paired with
state coordinates. The column at such a pair is unchanged by enlarging
the scope. All input conditions, including fixed and three-cell laws,
remain among the known rows. For the fixed menu we use the named blocks
of primitive replies. For the free menu a scalar functional has unit cost.
-/

namespace SHIGURE.Ariadne.Regular

open Matrix Network Module Query Query.Decision
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  (B : Layout K) {S T : Set B.Candidate} (st : S ⊆ T)

include st in
/-- Always permitted and chosen edges of Construction 21.1 remain among
the columns selected at the larger scope. -/
theorem enabled_mono : enabled B S ⊆ enabled B T := by
  rintro e (always | ⟨c, hc, rfl⟩)
  · exact .inl always
  · exact .inr ⟨c, st hc, rfl⟩

namespace Data

variable {k I N A Ω J : Type*} {D : J → Type*} [Field k]
  [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
  [Fintype (Edge V)] [DecidableEq (Edge V)]
  (F : Data k I N A Ω K) [Fintype ↥(enabled B S)]

local notation "U" => (F.equations B S)
local notation "W" => (F.equations B T)

include st in
/-- In (21.9) every old column is still present with the same face
values. Consequently the original correction image is included. -/
theorem selected_range_mono [Fintype ↥(enabled B T)] :
    (U).D.mulVecLin.range ≤ (W).D.mulVecLin.range := by
  rw [range_mulVecLin, range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨⟨e, a⟩, rfl⟩
  exact ⟨(⟨e.val, enabled_mono B st e.property⟩, a), rfl⟩

variable
  (L : Edge V → (A → k) ≃ᵃ[k] (A → k)) (aligned : F.Aligned)
  {x : (F.equations B S).inputs} (rep : Nonempty (Repair (F.network.actual L aligned x.val) B S))
  (row : ∀ j, D j → Ω)

include x rep

include st in
/-- Theorem 21.15 on the original primitive questions. Both optima
use the observations and correction outputs of the same generated family. -/
theorem scope_costs [Fintype ↥(enabled B T)] :
    ((W).costs row).1 ≤ ((U).costs row).1 ∧
      ((U).costs row).2 = ((W).costs row).2 := by
  classical
  have sol : (U).problem.Solvable x.val := (F.repair_iff B S L x.val aligned).mp rep
  have inc := F.selected_range_mono B st
  exact ⟨(U).problem.decision_count_anti (W).problem inc rfl rfl (U).L.mulVecLin
      (U).s ((U).question row) (x := x) sol,
    (U).problem.numerical_count_eq (W).problem inc rfl rfl (U).L.mulVecLin
      (U).s ((U).question row) (x := x) sol⟩

local notation "Q" => (Correction.ask (RepairCharts.Equations.inputs U) (fun f : Dual k (N → k) => f))

/-- Theorem 21.15 on the generated network with free scalar queries.
The matrices in (21.13) are obtained from its primitive operations. -/
theorem scope_rank_costs :
    adaptiveCount Q (U).decision =
      (((fromBlocks (U).D (U).B 0 (U).L).rank - (U).D.rank - (U).L.rank : ℕ) : ℕ∞) ∧
    adaptiveCount Q (U).numerical =
      (((fromRows (U).L (U).B).rank - (U).L.rank : ℕ) : ℕ∞) := by
  classical
  have sol : (U).problem.Solvable x.val := (F.repair_iff B S L x.val aligned).mp rep
  exact ⟨(U).decision_count_dual sol, (U).numerical_count_dual sol⟩

end Data
end SHIGURE.Ariadne.Regular
