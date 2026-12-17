import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceImage
import Formal.SHIGURE.Part4.DeformationsObstructions.SequencePrimitive
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceClass

/-! # The exact one-cochains for the protocol in (13.5) -/

noncomputable section
namespace SHIGURE.Alternating


open Cech

/-- The projection kernel is precisely the image of the Čech differential. -/
theorem exact_iff (x : Cochains coeff 1) :
    (∃ b, delta coeff 0 b = x) ↔ project (readEdge x) = 0 := by
  rw [project_zero]
  constructor
  · rintro ⟨b,rfl⟩
    exact dyadic_value b
  · rintro ⟨y,e⟩
    obtain ⟨b,hb⟩ := realizes y
    exact ⟨b,readEdge.injective (hb.trans e)⟩

end SHIGURE.Alternating
