import Formal.SHIGURE.Part4.DeformationsObstructions.TotalReduce
import Formal.SHIGURE.Part4.Ariadne.CompareLowPositive

/-! # The comparison in every positive cohomological degree -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Augmentation
variable {B : Grid.{w}} {K : CochainComplex Ab.{w} ℕ} (E : Augmentation B K)

open Ariadne.Recovery HomologicalComplex

/-- No new global coboundaries are introduced by the total complex. -/
theorem injective (H : E.Exact) (n : ℕ) :
    Function.Injective (homologyMap E.comparison (n+1)) := by
  apply (injective_iff E.comparison n).mpr
  rintro z ⟨b,hb⟩
  rw [B.total_d] at hb
  cases n with
  | zero =>
    obtain ⟨x,hx,_⟩ := E.last H 0 b z.val hb
    exact ⟨x,hx⟩
  | succ n =>
    obtain ⟨x,_,hx,_⟩ := E.reduce H n 0 (n+1) (Nat.zero_add _) b z.val hb
    exact ⟨x,hx⟩

/-- Each total cycle is a global cycle up to a total coboundary. -/
theorem surjective (H : E.Exact) (n : ℕ) :
    Function.Surjective (homologyMap E.comparison (n+1)) := by
  apply (surjective_iff E.comparison n).mpr
  intro z
  have hz : B.total.d (n+1) (n+2) z.val = 0 := z.property
  rw [B.total_d] at hz
  obtain ⟨x,b,hx,hb⟩ := E.reduce H n 0 (n+1) (Nat.zero_add _) z.val 0 (by
    rw [map_zero]
    exact hz)
  refine ⟨⟨x,hx⟩,b,?_⟩
  rw [B.total_d]
  exact hb

end Augmentation

end SHIGURE.Totalization
