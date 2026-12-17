import Formal.SHIGURE.Part4.Ariadne.NetworkDualProjection
import Formal.SHIGURE.Part4.Ariadne.TransversalZero

/-! # All dual supports in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (x y : F)
local notation "R" => ops true x y
local notation "T" => selection R R
local notation "σ" => scalar R R

open Transversal

/-- Every functional detecting the demand must detect both candidates. -/
theorem both_detected (f : Module.Dual F (Demand.O F design T σ))
    (hf : f (Demand.demand F design T σ (law true x y)) ≠ 0) :
    support (Demand.B F design T σ) f = Set.univ := by
  apply Set.eq_univ_of_forall
  intro d h
  obtain ⟨a,ha⟩ := candidate_onto x y d (Demand.demand F design T σ (law true x y))
  apply hf
  rw [← ha]
  exact DFunLike.congr_fun (show f.comp (Demand.B F design T σ d) = 0 from h) a

/-- A nonzero difference has a witness, and its support exhausts
the two candidates. -/
theorem full_family (h : y - x ≠ 0) :
    family F design T σ (law true x y) = {Set.univ} := by
  ext s
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact both_detected x y f hf
  · rintro (rfl : s = Set.univ)
    have hf : (obstructionLine x y).toLinearMap (Demand.demand F design T σ
        (law true x y)) ≠ 0 := (projected_target x y).symm ▸ h
    exact ⟨_,hf,both_detected x y _ hf⟩

/-- The demand is zero exactly on the diagonal in parameter space. -/
theorem demand_zero :
    Demand.demand F design T σ (law true x y) = 0 ↔ y - x = 0 := by
  rw [← (obstructionLine x y).injective.eq_iff, projected_target, map_zero]

/-- On the diagonal the witness family is empty. -/
theorem empty_family (h : y - x = 0) :
    family F design T σ (law true x y) = ∅ :=
  family_zero F design T σ (law true x y) ((demand_zero x y).mpr h)

end SHIGURE.Ariadne.Network
