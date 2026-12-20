import Formal.SHIGURE.Part6.RepairObservation.Conservation.FourDecision
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Four

/-! # The coordinate-only price in Example 21.18

## Implementation notes

The two pure coordinate directions distinguish the zero input from
insoluble inputs. Omitting either coordinate defeats any sufficient
finite set, so the reference-run bound also applies to adaptive rules.
The unrestricted comparison uses the exact same promised domain.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open Module Query.Decision Correction

section Pair
variable {k A V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup A] [Module k A]
  (p : V ≃ₗ[k] k × k) (E : Correction k V A W)

/-- The only allowed functionals in the coordinate model. -/
def coordinate : Bool → Dual k V
  | false => (LinearMap.fst k k k).comp p.toLinearMap
  | true => (LinearMap.snd k k k).comp p.toLinearMap

/-- Finite sufficient sets must contain both coordinates, and both suffice. -/
theorem coordinate_cover
    (test : ∀ v, E.direction v = 0 ↔ (p v).2 = (p v).1) (s : Finset Bool) :
    covers (coordinate p) ⊤ E.direction s ↔ s = Finset.univ := by
  rw [covers_iff]
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro j
    by_contra hj
    let d : k × k := if j then (0,1) else (1,0)
    have zero : ∀ i ∈ s, coordinate p i (p.symm d) = 0 := by
      intro i hi
      have ne : i ≠ j := fun e => hj (e ▸ hi)
      cases j <;> cases i <;> simp [coordinate, d] at ne ⊢
    have e := (test _).mp (h _ Submodule.mem_top zero)
    rw [p.apply_symm_apply] at e
    cases j <;> simp [d] at e
  · rintro rfl v _ h
    exact (test v).mpr ((h true (Finset.mem_univ _)).trans (h false (Finset.mem_univ _)).symm)

/-- The restricted minimum is two for a problem with this diagonal test. -/
theorem coordinate_count (sol : E.Solvable 0)
    (test : ∀ v, E.direction v = 0 ↔ (p v).2 = (p v).1) :
    adaptiveCount (ask (Set.univ : Set V) (coordinate p)) (fun v => E.Decision v.val) = 2 := by
  have shape : ∀ x : (Set.univ : Set V), ∀ v : V,
      v ∈ (Set.univ : Set V) ↔ v - x.val ∈ (⊤ : Submodule k V) :=
    fun _ _ => iff_of_true trivial Submodule.mem_top
  rw [E.decision_count (x := ⟨0, trivial⟩) _ shape sol]
  apply le_antisymm
  · refine (minCount_le ((coordinate_cover p E test Finset.univ).mpr rfl)).trans ?_
    simp
  · apply le_minCount
    intro s h
    rw [(coordinate_cover p E test s).mp h]
    simp

end Pair

namespace Four
open AffineTower Network
variable (x y : F)
local notation "T" => ops true x y
local notation "lin" => scalar T T

/-- Two exact coordinate readings are necessary and sufficient on the original input. -/
theorem coordinate_optimum :
    adaptiveCount (ask (Set.univ : Set (Input x y)) (coordinate (inputs x y)))
      (fun v => (equation design ∅ F lin).Decision v.val) = 2 :=
  coordinate_count (inputs x y) (equation design ∅ F lin)
    (equation_solvable_zero design ∅ F lin) fun d =>
      (direction_zero_iff design ∅ F lin d).trans (empty_test x y d)

/-- The single difference query is sufficient on the entire promised input. -/
theorem difference_suffices :
    covers (fun _ : Unit => (Correction.Diagonal.difference F).comp (inputs x y).toLinearMap)
      ⊤ (equation design ∅ F lin).direction Finset.univ :=
  (covers_iff _ _ _ _).mpr fun d _ h => (direction_zero_iff design ∅ F lin d).mpr
    ((difference_test x y d).mpr (h () (Finset.mem_univ ())))

/-- Example 21.18. The free and coordinate-only optima are one and two. -/
theorem prices :
    decisionCount design ∅ F lin = 1 ∧
      adaptiveCount (ask (Set.univ : Set (Input x y)) (coordinate (inputs x y)))
        (fun v => (equation design ∅ F lin).Decision v.val) = 2 :=
  ⟨empty_cost x y, coordinate_optimum x y⟩

end Four
end SHIGURE.Ariadne.Conservation
