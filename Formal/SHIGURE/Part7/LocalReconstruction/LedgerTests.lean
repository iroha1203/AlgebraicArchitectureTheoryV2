import Formal.SHIGURE.Part7.LocalReconstruction.LedgerProjection
import Formal.SHIGURE.Part7.LocalReconstruction.LedgerNative
import Formal.SHIGURE.Part7.LocalReconstruction.LedgerPhase

/-! # Comparison tests on the two ledgers of Example 22.6(1)

## Implementation notes

The two sum-projection ledgers differ by putting the entire increment
into opposite coordinates. Exchanging those coordinates respects every
operation between the two ledgers but fails on the first ledger alone.
The diagonal respects the basis, whereas the exchange moves it. A third
valid record has a projection to just the first coordinate.
-/

namespace SHIGURE.Reconstruction.SplitLedger.Test

open CategoryTheory Polynomial SemanticChanges SemanticChanges.CompletionCandidates

noncomputable section

local notation "D" => Subtype.val (ledgerSplitData (1 : ℤ) 0)
local notation "E" => Subtype.val (ledgerSplitData (0 : ℤ) 0)
local notation "s" => swap ℤ

/-- The exchange reverses the entries at every test algebra. -/
theorem exchange (A : Type) [CommRing A] [Algebra ℤ A] (v : Fin 2 → A) (j : Fin 2) :
    act (s).hom A v j = v j.rev := by
  rw [act, swap, LinearGraph.app_read]
  rfl

/-- One increment at zero witnesses failure of preservation on the first ledger. -/
theorem fails_step : ¬ Preserves D D (s).hom := by
  intro h
  have hz : act (s).hom ℤ 0 = 0 := funext fun _ => exchange ℤ 0 _
  have e := (h (CommAlgCat.of ℤ ℤ) 0).2 .apply 1
  change act (s).hom ℤ ((D).step ℤ .apply 0 1) =
    (D).step ℤ .apply (act (s).hom ℤ 0) 1 at e
  rw [hz, LedgerRawData.step, ledgerSplit_i_coordinates] at e
  simp only [map_one, sub_self, map_zero, one_mul, zero_mul, zero_add] at e
  exact swap_slots.2 e

/-- Holding the ledger fixed, the same pair tests all three comparison predicates. -/
theorem comparison_tests :
    Commutes D D (StateIso.refl ℤ).hom ∧ ¬ Commutes D D (s).hom ∧
    Preserves D D (StateIso.refl ℤ).hom ∧ ¬ Preserves D D (s).hom ∧
    Intertwines D D (StateIso.refl ℤ).unit ∧ ¬ Intertwines D D (s).unit := by
  have yes : Commutes D D (StateIso.refl ℤ).hom := (Compare.refl D).property
  have no := (commutes_steps D D (s).hom).not.mpr fails_step
  exact ⟨yes, no, (commutes_steps _ _ _).mp yes, fails_step,
    (commutes_iff _ _ _).mp yes, (commutes_iff _ _ _).not.mp no⟩

/-- The exchange graph requires its own inverse. A diagonal inverse cannot pass. -/
theorem inverse_tests :
    (∃ f : StateIso ℤ, f.hom = (s).hom ∧ f.inv = (s).hom) ∧
    ¬ ∃ f : StateIso ℤ, f.hom = (s).hom ∧ f.inv = (StateIso.refl ℤ).hom := by
  refine ⟨⟨s, rfl, rfl⟩, ?_⟩
  rintro ⟨f, he, hi⟩
  rw [StateIso.ext he] at hi
  change (s).hom = (StateIso.refl ℤ).hom at hi
  apply comparison_tests.2.1
  rw [hi]
  exact comparison_tests.1

/-- The exchange respects the readout and both operations when the target ledger
receives its increment in the opposite coordinate. -/
theorem preserves_exchange : Preserves D E (s).hom := by
  intro A v
  constructor
  · have l : (E).read A (act (s).hom A v) = act (s).hom A v 0 + act (s).hom A v 1 :=
      ledgerSplit_nativeArrow_state _ _ _ _
    have r : (D).read A v = v 0 + v 1 := ledgerSplit_nativeArrow_state _ _ _ _
    rw [l, r, exchange, exchange]
    exact add_comm _ _
  · intro op a
    cases op with
    | apply =>
      rw [LedgerRawData.step, LedgerRawData.step, ledgerSplit_i_coordinates,
        ledgerSplit_i_coordinates]
      funext j
      rw [exchange, Pi.add_apply, Pi.add_apply, exchange]
      fin_cases j <;> simp
    | compact =>
      rw [LedgerRawData.step, LedgerRawData.step, ledgerSplit_j_coordinates,
        ledgerSplit_j_coordinates]
      funext j
      rw [exchange, Pi.add_apply, Pi.add_apply, exchange]
      fin_cases j <;> simp

local notation "G" => (Fixed.split ((1 : ℤ), 0))
local notation "H" => (Fixed.split ((0 : ℤ), 0))

/-- Reading this particular arrow uses all the original graph equations. -/
def exchangeArrow : (G).val ⟶ (H).val := by
  refine (show Compare (G).val.val.data (H).val.val.data from ⟨s, ?_⟩)
  change Commutes (Raw.read D).data (Raw.read E).data (s).hom
  rw [Raw.data_read, Raw.data_read]
  exact (commutes_steps _ _ _).mpr preserves_exchange

/-- The diagonal passes both basis tests and the genuine exchange comparison fails. -/
theorem basis_tests :
    FixesBasis (𝟙 (G).val) ∧ ¬ FixesBasis exchangeArrow := by
  refine ⟨(fixesBasis_iff _).mpr (arrows_id _), fun h => ?_⟩
  obtain ⟨he, _⟩ := fixed_basis exchangeArrow h
  have e : G = H := Subtype.ext he
  have ht := congrArg Fixed.trials e
  rw [Fixed.trials_split, Fixed.trials_split] at ht
  exact one_ne_zero (congrArg Prod.fst ht)

/-- A different permissible public projection, with the first coordinate as section. -/
def first : LedgerCoefficients ℤ := ⟨![1, 0, 1, 0, 0, 0], by simp⟩

/-- Admissibility of the public interface leaves the choice of projection open. -/
theorem projection_tests : IsSum (G).val ∧ ¬ IsSum (solutions first) := by
  refine ⟨(G).property, fun h => ?_⟩
  have he := ((isSum_iff _).mp h).2
  rw [← solutions_entries, Equiv.symm_apply_apply] at he
  exact zero_ne_one (show (0 : ℤ) = 1 from he)

end

end SHIGURE.Reconstruction.SplitLedger.Test

namespace SHIGURE.Reconstruction.Phase

open ConstrainedChanges.PhaseLedger

/-- All four restricted operations are defined on both repaired integer records.
Only the first satisfies the additional requirement that both slots be units. -/
theorem evaluation_tests :
    (∃ W : Evaluated ℤ, W.val.raw = Raw.read ⟨1, 1, 1⟩) ∧
    (∃ W : Record ℤ, W.raw = Raw.read ⟨0, 1, 1⟩) ∧
    ¬ ∃ W : Evaluated ℤ, W.val.raw = Raw.read ⟨0, 1, 1⟩ := by
  let c : Candidate ℤ := ⟨⟨1, 1, 1⟩, (factors_iff_words _).mp (repaired_accepted 1 1)⟩
  let d : Candidate ℤ := ⟨⟨0, 1, 1⟩, (factors_iff_words _).mp (repaired_accepted 0 1)⟩
  refine ⟨⟨⟨Record.read c, isUnit_one, isUnit_one⟩, rfl⟩, ⟨Record.read d, rfl⟩, ?_⟩
  rintro ⟨W, he⟩
  have h := W.property.1
  rw [he] at h
  exact not_isUnit_zero (show IsUnit (0 : ℤ) from h)

end SHIGURE.Reconstruction.Phase
