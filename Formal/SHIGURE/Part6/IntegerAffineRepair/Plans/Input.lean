import Formal.SHIGURE.Part6.RepairObservation.Effective.Anchor
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.AffineSystems
import Formal.SHIGURE.Part6.RepairObservation.Linear.Weighted

/-! # Distinguishing empty information from a uniformly insoluble family

## Implementation notes

Theorem 21.23. A translate in Setting 21.22 already contains its origin.
An empty family can arise one step earlier when known equations are
imposed on a generated lattice. Solve those equations before forming
the joint system for a soluble anchor. The two failures have different
observation images even when both optimal costs are zero.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith Query Query.Decision
open scoped NNReal

variable {n p q k l : ℕ} (L : Smith.System ℤ l n k)
  (D : Mat ℤ q p) (B : Mat ℤ q n) (b : Fin q → ℤ)

/-- First solve only the available information. The remaining generators
include every direction even if the original columns were redundant. -/
def prepareInteger : Option (Data ℤ n p q (k - (L.form integerStrategy).diag.rank)) :=
  (L.solve integerStrategy).map fun v => ⟨D, B, b, v, L.directions integerStrategy⟩

/-- The first failure identifies exactly the empty input family. -/
theorem prepareInteger_none :
    prepareInteger L D B b = none ↔ ¬ ∃ v, L.Admits v := by
  rw [prepareInteger, Option.map_eq_none_iff, Smith.System.integer_none_iff]

/-- Every input and the entire correction equation pass unchanged
from the supplied presentation to the computed translate. -/
theorem prepareInteger_some {P} (h : prepareInteger L D B b = some P) :
    P.D = D ∧ P.B = B ∧ P.b = b ∧ L.Admits P.v₀ ∧
    P.T = L.directions integerStrategy ∧ P.F = {v | L.Admits v} := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  have ok := L.solve_some integerStrategy hv
  refine ⟨rfl, rfl, rfl, ok, rfl, ?_⟩
  ext x
  rw [Data.mem_F_iff]
  exact (L.all_points integerStrategy ok x).symm

/-- Failure of the anchor computation after preparation means that
there are inputs but none of them can be repaired. -/
theorem prepareInteger_no_anchor {P} (h : prepareInteger L D B b = some P) :
    P.anchor integerStrategy = none ↔
      (∃ v, L.Admits v) ∧ ¬ ∃ v, L.Admits v ∧ ∃ z, D *ᵥ z = b + B *ᵥ v := by
  obtain ⟨hd, hb, hc, hv, _, hf⟩ := prepareInteger_some L D B b h
  rw [P.anchor_none_iff, hf, and_iff_right (show ∃ v, L.Admits v from ⟨_, hv⟩),
    ← hd, ← hb, ← hc]
  exact Iff.rfl

/-- On the empty family, even the empty list has no realized record.
Both costs vanish without a solvability hypothesis. -/
theorem prepareInteger_empty_costs {J : Type*} {A : J → Type*}
    [∀ j, AddCommGroup (A j)] (Q : ∀ j, (Fin n → ℤ) →ₗ[ℤ] A j) (c : J → ℝ≥0)
    (h : prepareInteger L D B b = none) :
    let F := {v | L.Admits v}
    let E : Correction ℤ (Fin n → ℤ) (Fin p → ℤ) (Fin q → ℤ) := ⟨D.mulVecLin, B.mulVecLin, b⟩
    adaptiveCost (ask F Q) (fun v => E.Decision v.val) c = 0 ∧
      adaptiveCost (ask F Q) (fun v => E.Valid v.val) c = 0 ∧
      ∀ s, Set.range (observe (ask F Q) s) = ∅ := by
  intro F E
  letI : IsEmpty F := ⟨fun v => (prepareInteger_none L D B b).mp h ⟨_, v.property⟩⟩
  obtain ⟨d, a⟩ := E.impossible_costs Q c (F := F) (fun v => isEmptyElim v)
  exact ⟨d, a, (E.empty_counts Q F).2.2⟩

end SHIGURE.Correction.Effective
