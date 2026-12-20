import Formal.SHIGURE.Part6.OverwritePareto.Specified.Costs
import Formal.SHIGURE.Part6.RepairObservation.Linear.Rank

/-! # Free scalar observations on a prescribed overwrite set

## Implementation notes

Proposition 21.30 has finitely many face coordinates. The parameter
space itself can have arbitrary dimension. To apply the finite-dimensional
bounds of (21.13), restrict each candidate reading to a linear section of
the hidden output image. In the other direction pull the readings of
that image back along the actual effective operator. Only the proofs of
the unrestricted minima make these choices of linear coordinates.
-/

namespace SHIGURE.Correction
open Module Query.Decision
open scoped NNReal ENNReal

variable {k P Y : Type*} [Field k] [AddCommGroup P] [Module k P]
  [AddCommGroup Y] [Module k Y] (N : Submodule k P) (C : P →ₗ[k] Y)

/-- API for Proposition 21.30. Restrict a scalar menu to a section of
the output image. The restricted replies must separate that whole image. -/
theorem rank_le_card_of_finite_range [FiniteDimensional k (C.comp N.subtype).range]
    {J : Type*} (q : J → Dual k P) (S : Finset J) (h : covers q N C S) :
    finrank k (C.comp N.subtype).range ≤ S.card := by
  let L := C.comp N.subtype
  obtain ⟨g, hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let r := fun j => (q j).comp (N.subtype.comp g)
  have cov : covers r ⊤ (LinearMap.id : L.range →ₗ[k] L.range) S := by
    apply (covers_iff _ _ _ _).mpr
    intro y _ hz
    have z := (covers_iff q N C S).mp h (g y).val (g y).property hz
    have eq : L.rangeRestrict (g y) = y := LinearMap.congr_fun hg y
    exact Subtype.ext ((congrArg Subtype.val eq).symm.trans z)
  have bound := rank_le_card _ _ _ _ cov
  rw [LinearMap.id_comp, Submodule.range_subtype, finrank_top] at bound
  exact bound

variable [FiniteDimensional k Y]

/-- API for Proposition 21.30. Scalar coordinates of the hidden image
pull back to readings on the entire parameter space. Repeated rows do
not require duplicate questions. -/
theorem exists_rank_cover_of_finite_target :
    ∃ S : Finset (Dual k P), covers (fun f => f) N C S ∧
      S.card ≤ finrank k (C.comp N.subtype).range := by
  classical
  let L := C.comp N.subtype
  obtain ⟨T, hT, bound⟩ := exists_rank_cover L.range (LinearMap.id : Y →ₗ[k] Y)
  refine ⟨T.image (fun f => f.comp C), (covers_iff _ _ _ _).mpr ?_,
    Finset.card_image_le.trans ?_⟩
  · intro v hv hz
    apply (covers_iff _ _ _ _).mp hT (C v) ⟨⟨v, hv⟩, rfl⟩
    exact fun f hf => hz (f.comp C) (Finset.mem_image_of_mem _ hf)
  · rw [LinearMap.id_comp, Submodule.range_subtype] at bound
    exact bound

/-- Proposition 21.30. The extended cardinality and unit-price infima
over the full dual agree with the rank, in their respective orders. -/
theorem dual_minima_of_finite_target :
    minCount (covers (fun f : Dual k P => f) N C) =
        (finrank k (C.comp N.subtype).range : ℕ∞) ∧
      minCost (fun _ => 1) (covers (fun f : Dual k P => f) N C) =
        (finrank k (C.comp N.subtype).range : ℝ≥0∞) := by
  obtain ⟨S, hs, bound⟩ := exists_rank_cover_of_finite_target N C
  have price (T : Finset (Dual k P)) :
      setCost (fun _ => 1) T = (T.card : ℝ≥0∞) := by simp [setCost_eq_coe]
  constructor
  · refine le_antisymm ((minCount_le hs).trans ?_) (le_minCount ?_)
    · exact_mod_cast bound
    · intro T ht
      exact_mod_cast rank_le_card_of_finite_range N C _ T ht
  · refine le_antisymm ((minCost_le _ hs).trans ?_) (le_minCost ?_)
    · rw [price]
      exact_mod_cast bound
    · intro T ht
      rw [price]
      exact_mod_cast rank_le_card_of_finite_range N C _ T ht

end SHIGURE.Correction

namespace SHIGURE.Ariadne.Network.Primitives

open Correction Query Query.Decision
universe u p v w t r s
variable {R : Type u} [Field R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))
open Module
open scoped NNReal ENNReal
variable (N : Submodule R P) (v₀ : P)
  (sol : ∃ x : {v : P | v - v₀ ∈ N}, ∃ a, D.Laws K a x.val)
  [Finite W.F] [FiniteDimensional R A]

local notation "Q" => (ask (fun v => v - v₀ ∈ N) (fun f : Dual R P => f))

include sol

/-- Proposition 21.30. With all scalar linear readings, both optimal
counts equal the rank of the effective input operator restricted to N. -/
theorem overwrite_dual_counts :
    staticCount Q (fun x => (D.overwriteSystem K).Valid x.val) =
        (finrank R ((D.overwriteB K).comp N.subtype).range : ℕ∞) ∧
      adaptiveCount Q (fun x => (D.overwriteSystem K).Valid x.val) =
        (finrank R ((D.overwriteB K).comp N.subtype).range : ℕ∞) := by
  obtain ⟨hs, ha⟩ := D.overwrite_counts K N v₀ sol (fun f : Dual R P => f)
  have e := (dual_minima_of_finite_target N (D.overwriteB K)).1
  exact ⟨hs.trans e, ha.trans e⟩

/-- Proposition 21.30 for the nonnegative prices of Theorem 21.21.
Here the available menu may be infinite, with each scalar charged once
per occurrence in the run. -/
theorem overwrite_dual_costs :
    staticCost Q (fun x => (D.overwriteSystem K).Valid x.val) (fun _ => 1) =
        (finrank R ((D.overwriteB K).comp N.subtype).range : ℝ≥0∞) ∧
      adaptiveCost Q (fun x => (D.overwriteSystem K).Valid x.val) (fun _ => 1) =
        (finrank R ((D.overwriteB K).comp N.subtype).range : ℝ≥0∞) := by
  obtain ⟨hs, ha⟩ := D.overwrite_costs K N v₀ sol (fun f : Dual R P => f) (fun _ => 1)
  have e := (dual_minima_of_finite_target N (D.overwriteB K)).2
  exact ⟨hs.trans e, ha.trans e⟩

/-- The unrestricted menu of Proposition 21.30 admits a single optimal
rule for both price and count. It queries the same rank-sized set once
per input and returns a fully evaluated answer. -/
theorem overwrite_dual_optimal :
    ∃ S : Finset (Dual R P), S.card = finrank R ((D.overwriteB K).comp N.subtype).range ∧
      ∃ r, Correct Q (fun x => (D.overwriteSystem K).Valid x.val) r ∧
        (∀ x, ∃ z, Runs Q r x [] S.toList z ∧ (D.overwriteSystem K).Valid x.val z) ∧
        worstCount Q r = (S.card : ℕ∞) ∧ worstCost Q r (fun _ => 1) = (S.card : ℝ≥0∞) := by
  obtain ⟨x, a, ha⟩ := sol
  obtain ⟨S, hs, le⟩ := exists_rank_cover_of_finite_target N (D.overwriteB K)
  have card := le_antisymm le (rank_le_card_of_finite_range _ _ _ _ hs)
  have sel := (D.overwrite_selects_iff K N v₀ ⟨x, a, ha⟩ (fun f : Dual R P => f) S).mpr hs
  obtain ⟨r, hc, runs, cost⟩ := exists_rule_cost_of_selects (fun _ => 1) x (s := S) sel
  refine ⟨S, card, r, hc, runs, le_antisymm (worstCount_le_iff.mpr ?_) ?_, ?_⟩
  · intro y js z run
    obtain ⟨_, run', _⟩ := runs y
    rw [(run.unique run').1, Finset.length_toList]
  · rw [card, ← (D.overwrite_dual_counts K N v₀ ⟨x, a, ha⟩).2]
    exact hc.adaptiveCount_le
  · simpa [setCost_eq_coe] using cost

end SHIGURE.Ariadne.Network.Primitives
