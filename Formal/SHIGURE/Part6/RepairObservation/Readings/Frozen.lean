import Formal.SHIGURE.Part6.RepairObservation.Readings.Probes

/-! # Feasibility and numerical answers with both candidate edges frozen

Example 21.7. We compare against every repair of the original network.
The solution tuple retains the free label on the reflection. The single
difference question is already optimal for feasibility, while recovering
a numerical tuple costs two questions even for adaptive rules.
-/

noncomputable section

namespace SHIGURE.Ariadne.Network.Readings
open Correction Module Query.Decision

open scoped QuotientGroup
local notation "E₀" => Diagonal.problem F

/-- Example 21.7 in the empty scope. The allowed pair of labels gives
exactly the two equations of Example 11.14 with the forbidden labels zero. -/
theorem frozen_valid (v a : F × F) :
    (E₀).Valid v (some a) ↔ Pass true v.1 v.2 ∅ (a.1, a.2, 0, 0) := by
  rw [Correction.valid_some, Diagonal.rhs]
  change (a.1, a.1) = v ↔ _
  simp [Pass, Prod.ext_iff]

/-- All numerical solutions, with their irrelevant second coordinate,
correspond to the actual repairs of Example 11.14. -/
def frozen_equiv (v : F × F) :
    {a // (E₀).Valid v (some a)} ≃ Repairs true v.1 v.2 ∅ :=
  Equiv.trans
    { toFun := fun a => ⟨(a.val.1, a.val.2, 0, 0), (frozen_valid _ _).mp a.property⟩
      invFun := fun q => ⟨(q.val.1, q.val.2.1), by
        rcases q with ⟨⟨u,h,z,w⟩, hp⟩
        obtain rfl := hp.1 (Set.notMem_empty _)
        obtain rfl := hp.2.1 (Set.notMem_empty _)
        exact (frozen_valid _ _).mpr hp⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨u,h,z,w⟩,hp⟩
        obtain rfl := hp.1 (Set.notMem_empty _)
        obtain rfl := hp.2.1 (Set.notMem_empty _)
        rfl }
    (answers true v.1 v.2 ∅).symm

/-- The original network is repairable precisely on the diagonal. -/
theorem repairable (v : F × F) :
    Nonempty (Repairs true v.1 v.2 ∅) ↔ v.2 = v.1 := by
  rw [← Diagonal.solvable F]
  constructor
  · rintro ⟨r⟩
    exact ⟨((frozen_equiv v).symm r).val, ((frozen_equiv v).symm r).property⟩
  · rintro ⟨a, ha⟩
    exact ⟨frozen_equiv v ⟨a, ha⟩⟩

/-- The obstruction quotient is exactly the quotient by the kernel
of the difference reading. -/
theorem difference_kernel : (Diagonal.difference F).ker = (E₀).D.range := by
  ext v
  rw [LinearMap.mem_ker, ← Diagonal.rhs F v]
  rw [← Correction.solvable_iff_mem, Diagonal.rhs, Diagonal.solvable]
  exact sub_eq_zero

/-- The quotient coordinate of (21.8) at the empty scope. -/
def differenceQuotient : ((F × F) ⧸ (E₀).D.range) ≃ₗ[F] F :=
  (Submodule.quotEquivOfEq _ _ difference_kernel.symm).trans
    ((Diagonal.difference F).quotKerEquivOfSurjective (fun t =>
      ⟨(0, t), sub_zero t⟩))

/-- This is the actual value of the obstruction, including its sign. -/
theorem differenceQuotient_apply (x y : F) :
    differenceQuotient ((E₀).obstruction (x,y)) = y - x := by
  rw [Correction.obstruction, Diagonal.rhs]
  rfl

/-- A single difference response suffices for the first kernel test. -/
theorem difference_works : covers query ⊤ (E₀).direction {none} := by
  rw [covers_iff]
  intro n _ h
  rw [Correction.direction_eq_zero, ← difference_kernel]
  exact h none (by simp)

/-- One right hand side component still varies along the soluble line. -/
theorem common_impossible :
    ¬ ∃ a, (E₀).Valid (0,0) (some a) ∧ (E₀).Valid (1,1) (some a) := by
  rintro ⟨a, h, k⟩
  rw [Correction.valid_some, Diagonal.rhs] at h k
  exact zero_ne_one (congrArg Prod.fst (h.symm.trans k))

/-- Example 21.7. The optimal worst decision length is one. -/
theorem frozen_decision :
    adaptiveCount (ask Set.univ query) (fun v => (E₀).Decision v.val) = 1 := by
  rw [Correction.decision_count _ _ whole (x := ⟨(0,0), trivial⟩)
    ((Diagonal.solvable F 0 0).mpr rfl)]
  apply le_antisymm
  · exact (minCount_le difference_works).trans (by decide)
  · apply le_minCount
    intro s hs
    have hn : s.Nonempty := by
      by_contra h
      have he := (covers_iff _ _ _ _).mp hs (0,1) Submodule.mem_top
        (fun j hj => (h ⟨j, hj⟩).elim)
      rw [Correction.direction_eq_zero, ← difference_kernel] at he
      exact one_ne_zero ((sub_zero (1 : F)).symm.trans he)
    exact_mod_cast Finset.card_pos.mpr hn

/-- In contrast, outputting a correction, or failure when appropriate,
requires two questions on this same fiber. -/
theorem frozen_numerical :
    adaptiveCount (ask Set.univ query) (fun v => (E₀).Valid v.val) = 2 := by
  rw [Correction.numerical_count _ _ whole (x := ⟨(0,0), trivial⟩)
    ((Diagonal.solvable F 0 0).mpr rfl)]
  exact right_hand_side_count

end SHIGURE.Ariadne.Network.Readings
