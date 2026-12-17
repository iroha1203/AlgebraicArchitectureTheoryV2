import Formal.SHIGURE.Part4.Ariadne.NetworkRowsEquivalence
import Formal.SHIGURE.Part4.Ariadne.NetworkRowsArrows

/-! # Free coordinates and both signs in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

/-- Twice a field element is its negative in characteristic three. -/
theorem twice (a : F) : 2 * a = -a := by
  rw [show (2 : F) = -1 by decide, neg_one_mul]

/-- The reflected equations determine u and v with z and h free. -/
theorem reflected (x y : F) (S : Set design.Candidate) (u h z v : F) :
    Pass true x y S (u,h,z,v) ↔
      u = x - z ∧ v = y - x - z ∧ (b ∉ S → z = 0) ∧ (c ∉ S → v = 0) := by
  have hz : z + z = -z := (two_mul z).symm.trans (twice z)
  have eq : x - z - z = x + z := by rw [sub_sub, hz, sub_neg_eq_add]
  simp only [Pass, if_true]
  constructor
  · rintro ⟨b',c',f,g⟩
    have hu := eq_sub_of_add_eq f
    rw [hu,eq] at g
    exact ⟨hu, (eq_sub_of_add_eq' g).trans (sub_sub y x z).symm, b',c'⟩
  · rintro ⟨rfl,rfl,hb,hc⟩
    exact ⟨hb,hc,sub_add_cancel _ _, by rw [eq,sub_sub,add_sub_cancel]⟩

/-- In the straight case h becomes determined while v becomes free. -/
theorem straight (x y : F) (S : Set design.Candidate) (u h z v : F) :
    Pass false x y S (u,h,z,v) ↔
      u = x - z ∧ h = 2 * (y - x - v) ∧ (b ∉ S → z = 0) ∧ (c ∉ S → v = 0) := by
  simp only [Pass, Bool.false_eq_true, if_false, twice]
  constructor
  · rintro ⟨b',c',f,g⟩
    have hu := eq_sub_of_add_eq f
    refine ⟨hu, ?_, b', c'⟩
    rw [← g, ← f]
    abel
  · rintro ⟨rfl,rfl,hb,hc⟩
    exact ⟨hb,hc,sub_add_cancel _ _, by abel⟩

end SHIGURE.Ariadne.Network
