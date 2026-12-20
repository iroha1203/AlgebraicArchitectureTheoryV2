import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization
import Mathlib.Data.ZMod.Basic

/-! # Feasibility and a concrete answer for twice an integer

Example 21.26, first case.

## Implementation notes

A concrete correct answer is an integer solving the equation or the
failure symbol on an infeasible input. The distinction between deciding
feasibility and selecting a common answer already occurs at 0 and 2.
For additive observations one can also prove the stronger necessity of
retaining the entire input by comparing arbitrary doubled values.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction.Parity

/-- The observation of an integer in the first case of Example 21.26. -/
def read (v : ℤ) : ZMod 2 := v

/-- The two possible forms of output for the scalar system in (21.14). -/
def Valid (v : ℤ) : Option ℤ → Prop
  | some h => 2 * h = v
  | none => ¬ ∃ h : ℤ, 2 * h = v

/-- An evaluated answer must solve the exact integer equation. -/
theorem valid_some (v h : ℤ) : Valid v (some h) ↔ 2 * h = v := Iff.rfl

/-- The residue test at modulus two is exactly integer solvability. -/
theorem read_zero_iff (v : ℤ) : read v = 0 ↔ ∃ h : ℤ, 2 * h = v := by
  rw [read, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun ⟨h, hh⟩ => ⟨h, hh.symm⟩, fun ⟨h, hh⟩ => ⟨h, hh.symm⟩⟩

/-- Precisely the nonzero parity permits the failure symbol. -/
theorem valid_none (v : ℤ) : Valid v none ↔ read v ≠ 0 :=
  (read_zero_iff v).not.symm

/-- At zero and two the same numerical answer has opposite validity.
The input one requires the failure symbol, which is incorrect at zero. -/
theorem output_pair :
    Valid 0 (some 0) ∧ ¬ Valid 2 (some 0) ∧ Valid 1 none ∧ ¬ Valid 0 none := by
  rw [valid_some, valid_some, valid_none, valid_none]
  decide

/-- Feasibility is constant on every fiber of the parity observation. -/
theorem decision_sufficient : Query.Sufficient read (fun v => ∃ h : ℤ, 2 * h = v) := by
  intro v w hv
  apply propext
  dsimp only
  rw [← read_zero_iff, ← read_zero_iff, hv]

/-- The even input determines the unique correct answer. -/
theorem valid_double (v : ℤ) (a : Option ℤ) : Valid (2 * v) a ↔ a = some v := by
  cases a with
  | none => exact iff_of_false (fun hn => hn ⟨v, rfl⟩) (by simp)
  | some h =>
    change 2 * h = 2 * v ↔ some h = some v
    rw [Option.some.injEq]
    omega

/-- The witness pair of Example 21.26 has equal residues and admits
no common output of either kind. -/
theorem no_common :
    read 0 = read 2 ∧ ¬ ∃ a, Valid 0 a ∧ Valid 2 a := by
  have h₀ := read_zero_iff 0
  have h₂ := read_zero_iff 2
  refine ⟨(h₀.mpr ⟨0, by decide⟩).trans (h₂.mpr ⟨1, by decide⟩).symm, ?_⟩
  rintro ⟨a, ha, hb⟩
  have he := ((valid_double 0 a).mp ha).symm.trans ((valid_double 1 a).mp hb)
  exact (by decide : (some (0 : ℤ)) ≠ some 1) he

/-- No procedure returning a valid concrete answer can rely on parity alone. -/
theorem no_selection : ¬ Query.Selects read Valid := by
  rintro ⟨f, hf⟩
  have he : Set.rangeFactorization read 0 = Set.rangeFactorization read 2 :=
    Subtype.ext no_common.1
  exact no_common.2 ⟨_, hf 0, he.symm ▸ hf 2⟩

/-- The full integer reading gives an explicit total algorithm. -/
def answer (v : ℤ) : Option ℤ := if 2 ∣ v then some (v / 2) else none

/-- Return half the input on every even number and failure on every odd number. -/
theorem answer_valid (v : ℤ) : Valid v (answer v) := by
  rw [answer]
  split
  · change 2 * (v / 2) = v
    omega
  · intro h
    obtain ⟨x, hx⟩ := h
    exact ‹¬ 2 ∣ v› ⟨x, hx.symm⟩

/-- Reading the integer itself suffices for concrete answers. -/
theorem full_selection : Query.Selects (id : ℤ → ℤ) Valid :=
  ⟨fun v => answer v.val, answer_valid⟩

/-- In fact, among the additive observations of Setting 21.22 precisely
the injective ones determine a valid concrete answer. -/
theorem selects_iff_injective {G : Type*} [AddCommGroup G] (O : ℤ →+ G) :
    Query.Selects O Valid ↔ Function.Injective O := by
  constructor
  · rintro ⟨f, hf⟩ v w he
    have he' : O (2 * v) = O (2 * w) := by rw [two_mul, two_mul, map_add, map_add, he]
    have hv := (valid_double v _).mp (hf (2 * v))
    have hw := (valid_double w _).mp (hf (2 * w))
    exact Option.some.inj (hv.symm.trans ((congrArg f (Subtype.ext he')).trans hw))
  · intro hinj
    apply (Query.selects_iff O Valid).mpr
    rintro ⟨_, v, rfl⟩
    refine ⟨answer v, fun w hw => ?_⟩
    rw [hinj hw]
    exact answer_valid v

end SHIGURE.IntegerAffineRepair.Obstruction.Parity
