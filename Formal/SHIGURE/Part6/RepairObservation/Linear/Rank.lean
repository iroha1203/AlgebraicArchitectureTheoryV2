import Formal.SHIGURE.Part6.RepairObservation.Linear.Counts
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Optimal cardinality of unrestricted linear observations

Theorem 21.15, the first equalities in (21.13).

## Implementation notes

The lower bound works for any scalar menu. To attain it with the full
dual, extend the complete coordinate map of the range from the subspace
of hidden inputs. The output space itself need not be finite dimensional.
-/

namespace SHIGURE.Correction

open Module Query Query.Decision

variable {R V W : Type*} [Field R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] (N : Submodule R V) (C : V →ₗ[R] W)

variable [FiniteDimensional R V]

/-- Every feasible finite collection of scalar questions has at least
the rank of the output restricted to the known kernel. -/
theorem rank_le_card {J : Type*} (q : J → Dual R V) (s : Finset J)
    (hs : covers q N C s) :
    finrank R (C.comp N.subtype).range ≤ s.card := by
  let O := (measurement q (s : Set J)).comp N.subtype
  have hk : O.ker ≤ (C.comp N.subtype).ker := fun n hn => hs ⟨n.property, hn⟩
  have hm := Submodule.finrank_mono hk
  have h₁ := O.finrank_range_add_finrank_ker
  have h₂ := (C.comp N.subtype).finrank_range_add_finrank_ker
  have h₃ : finrank R O.range ≤ s.card := by
    have h : finrank R O.range ≤ finrank R (s → R) := O.range.finrank_le
    simpa only [Module.finrank_pi, Fintype.card_coe] using h
  omega

/-- A lower bound even for a restricted menu with no feasible subset. -/
theorem rank_le_minCount {J : Type*} (q : J → Dual R V) :
    (finrank R (C.comp N.subtype).range : ℕ∞) ≤ minCount (covers q N C) := by
  apply le_minCount
  intro s hs
  exact_mod_cast rank_le_card N C q s hs

/-- Extend the coordinate readings of the image of the restriction.
Taking the image of all indices counts each distinct reading at most once. -/
theorem exists_rank_cover :
    ∃ s : Finset (Dual R V), covers (fun f => f) N C s ∧
      s.card ≤ finrank R (C.comp N.subtype).range := by
  classical
  let L := C.comp N.subtype
  let b := finBasis R L.range
  obtain ⟨g, hg⟩ := (b.equivFun.toLinearMap.comp L.rangeRestrict).exists_extend
  let f := fun i : Fin (finrank R L.range) => (LinearMap.proj i).comp g
  refine ⟨Finset.univ.image f, (covers_iff _ _ _ _).mpr ?_, ?_⟩
  · intro v hv hz
    let n : N := ⟨v, hv⟩
    have z : b.equivFun (L.rangeRestrict n) = 0 := by
      change (b.equivFun.toLinearMap.comp L.rangeRestrict) n = 0
      rw [← hg]
      exact funext fun i => hz (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i))
    have hn : L.rangeRestrict n = 0 := b.equivFun.injective (z.trans (map_zero _).symm)
    exact congrArg Subtype.val hn
  · exact Finset.card_image_le.trans (by simp [L])

/-- Equation (21.13). With all scalar linear functionals available
at unit cost, the lower bound on the finite minimum is exact. -/
theorem minCount_dual :
    minCount (covers (fun f : Dual R V => f) N C) =
      (finrank R (C.comp N.subtype).range : ℕ∞) := by
  obtain ⟨s, hs, h⟩ := exists_rank_cover N C
  exact le_antisymm ((minCount_le hs).trans (by exact_mod_cast h))
    (rank_le_minCount N C _)

/-- No prior readings, so the full rank is required. -/
theorem minCount_dual_top :
    minCount (covers (fun f : Dual R V => f) ⊤ C) =
      (finrank R C.range : ℕ∞) := by
  rw [minCount_dual, LinearMap.range_comp, Submodule.range_subtype, Submodule.map_top]

end SHIGURE.Correction
