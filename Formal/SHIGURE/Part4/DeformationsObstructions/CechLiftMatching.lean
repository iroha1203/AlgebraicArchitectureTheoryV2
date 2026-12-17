import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftClass

/-! # Strict matching of lifts in Theorem 12.5 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} {M : Coeff.{u,v,w} U}

namespace Lifts
variable (L : Lifts.{u,v,w,t} M)

/-- Strict matching tests literal equality on every ordered pair. -/
def Matches (p : L.Choices) : Prop :=
  ∀ s : Simplex I 1, L.endValue p s 0 = L.endValue p s 1

/-- Vanishing of the actual difference means strict matching. -/
theorem matches_iff (p : L.Choices) : L.Matches p ↔ L.difference p = 0 := by
  letI := L.torsor
  exact ⟨fun h => funext fun s => vsub_eq_zero_iff_eq.mpr (h s),
    fun h s => vsub_eq_zero_iff_eq.mp (congrFun h s)⟩

/-- The obstruction detects whether choices can be made to match. -/
theorem matching_iff : L.specified = 0 ↔ ∃ p, L.Matches p := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (classOf_zero M (L.marked L.choose)).mp h
    refine ⟨L.translate L.choose (-a),(L.matches_iff _).mpr ?_⟩
    rw [difference_translate,map_neg,ha]
    exact add_neg_cancel _
  · rintro ⟨p,hp⟩
    rw [compute L p]
    apply (classOf_zero M _).mpr
    exact ⟨0,(map_zero _).trans ((L.matches_iff p).mp hp).symm⟩

end Lifts

end SHIGURE.Cech
