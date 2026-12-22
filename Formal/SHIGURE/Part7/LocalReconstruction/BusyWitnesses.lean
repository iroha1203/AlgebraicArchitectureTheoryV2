import Formal.SHIGURE.Part7.LocalReconstruction.BusyCoefficients
import Mathlib.Data.ZMod.Basic

/-! # Tests of the named observations in Example 8.15

## Implementation notes

In Theorem 22.2a(3) the two releases on the old domain have identical restriction graphs.
A raw record still checks the ambient formula. Lifting the raw record to
a full record additionally checks application on every algebra, where a
coefficient obstruction can disappear under change of base.
-/

universe u

namespace SHIGURE.Reconstruction.Phase

open ConstrainedChanges.PhaseLedger

/-- The prescribed ambient release occurs with the old parameter slots.
The other release, though identical on these solutions, cannot replace it. -/
theorem ambient_release_test :
    (∃ W : Raw ℤ, parameters W.slots = oldParameters ℤ 0 1 ∧
      W.stop = release (oldParameters ℤ 0 1)) ∧
    ¬ ∃ W : Raw ℤ, parameters W.slots = oldParameters ℤ 0 1 ∧
      W.stop = release ⟨0, 1, 1⟩ := by
  refine ⟨⟨Raw.read (oldParameters ℤ 0 1), rfl, rfl⟩, ?_⟩
  rintro ⟨W, hp, hs⟩
  apply forgotten_finish.2
  rw [← hp, ← W.stop_eq, hs]

/-- The exact obstruction to completing an ambient record with all four
graphs on solutions is the residual detected by the universal Busy update. -/
theorem record_exists_iff {R : Type u} [CommRing R] (p : Parameters R) :
    (∃ W : Record R, W.raw = Raw.read p) ↔ p.mu * p.delta * (1 - p.rho) = 0 := by
  constructor
  · rintro ⟨W, h⟩
    have he := (factors_iff (parameters W.raw.slots)).mp ⟨W.busy, W.factor⟩
    rw [h, Raw.parameters_read] at he
    exact he
  · intro h
    have hc := (factors_iff_words p).mp ((factors_iff p).mpr h)
    exact ⟨Record.read ⟨p, hc⟩, rfl⟩

/-- At the two unit parameters the repaired ledger has a full record,
whereas the ambient ledger with the old finish rule has none. -/
theorem unit_parameter_records :
    (∃ W : Record ℤ, W.raw = Raw.read ⟨1, 1, 1⟩) ∧
    ¬ ∃ W : Record ℤ, W.raw = Raw.read (oldParameters ℤ 1 1) := by
  rw [record_exists_iff, record_exists_iff]
  simp [oldParameters]

/-- Reduction modulo two creates a completion for the same ambient
parameters whose application failed over the integers. -/
theorem nonflat_completion :
    let p := oldParameters ℤ 2 1
    (¬ ∃ W : Record ℤ, W.raw = Raw.read p) ∧
    ∃ W : Record (ZMod 2), W.raw = Raw.read (Parameters.map ℤ (algebraMap ℤ (ZMod 2)) p) := by
  intro p
  rw [record_exists_iff, record_exists_iff]
  simp only [p, oldParameters, Parameters.map, map_ofNat, map_one, map_zero]
  decide

end SHIGURE.Reconstruction.Phase
