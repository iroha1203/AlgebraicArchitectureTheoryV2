import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordNormal

/-! # Uniqueness and the empty-region group in Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable {A B : Set (V ⊕ E)}
open FreeAbelianGroup

/-- The actual identity operation characterizes the entire subgroup. -/
theorem relation_iff (w : FreeAbelianGroup (atoms m A)) :
    w ∈ relations m A ↔ (perform m A w).toMul = 1 := by
  refine ⟨fun h => congrArg Additive.toMul (AddMonoidHom.mem_ker.mp (perform_relations h)),?_⟩
  intro h
  apply (QuotientAddGroup.eq_zero_iff w).mp
  exact (normal w).trans (by rw [h,letter_one])

/-- Distinct supported operations are never identified by the relations. -/
theorem letter_injective : Function.Injective (letter (m := m) (A := A)) := by
  intro x y e
  have h : letter (x * y⁻¹) = 0 := by rw [letter_mul,letter_inv,e,add_neg_cancel]
  exact mul_inv_eq_one.mp ((of_relation _).mp ((QuotientAddGroup.eq_zero_iff _).mp h))

/-- Normalization gives exactly one supported operation per semantic class. -/
theorem unique_letter (z : FreeAbelianGroup (atoms m A) ⧸ relations m A) :
    ∃! s, letter s = z := by
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (relations m A) z
  exact ⟨_,(normal w).symm,fun s hs => letter_injective (hs.trans (normal w))⟩

/-- In particular the generated quotient vanishes on every empty intersection. -/
theorem empty_semantic (m : ℕ) (U : I → Set (V ⊕ E)) (X : Region U) (h : X.val = ∅) :
    Subsingleton ((presentation m U).Group (op X)) := by
  change Subsingleton (FreeAbelianGroup (atoms m X.val) ⧸ relations m X.val)
  rw [h]
  constructor
  intro a b
  obtain ⟨s,rfl,_⟩ := unique_letter a
  obtain ⟨t,rfl,_⟩ := unique_letter b
  rw [empty_atom s,empty_atom t]

end Graph
end SHIGURE.Rotation
