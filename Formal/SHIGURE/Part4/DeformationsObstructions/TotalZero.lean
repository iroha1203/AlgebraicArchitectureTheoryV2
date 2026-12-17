import Formal.SHIGURE.Part4.DeformationsObstructions.TotalExact
import Formal.SHIGURE.Part4.Ariadne.CompareLowZero

/-! # Degree zero of the total comparison in §12.4 -/

noncomputable section
namespace SHIGURE.Totalization.Augmentation
open CategoryTheory
universe w

variable {B : Grid.{w}} {K : CochainComplex Ab.{w} ℕ} (E : Augmentation B K)

/-- In degree zero of the comparison following (12.3), there are no incoming
differentials. Exactness of the augmented rows lets us glue a closed total
cochain uniquely and detect that its global differential vanishes. -/
theorem zero_iso (H : E.Exact) : IsIso (HomologicalComplex.homologyMap E.comparison 0) := by
  apply (Ariadne.Recovery.zero_iff E.comparison).mpr
  constructor
  · intro x y h
    apply Subtype.ext
    apply H.injective 0
    exact congrArg Subtype.val h
  · intro z
    have hz : B.total.d 0 (0+1) z.val = 0 := z.property
    rw [B.total_d] at hz
    obtain ⟨x, hx, h⟩ := E.last H 0 z.val 0 (by
      rw [map_zero]
      exact hz)
    exact ⟨⟨x, hx⟩, Subtype.ext h.symm⟩

end SHIGURE.Totalization.Augmentation
