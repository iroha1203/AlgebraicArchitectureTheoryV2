import Formal.SHIGURE.Part4.DeformationsObstructions.ChartConstants
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCellTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTest
import Formal.SHIGURE.Part4.Ariadne.CellDiagramWhole

/-! # A fixed comparison invisible modulo two (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
namespace Test
namespace FixedChart

/-- Freeze both copies of the same path and the face comparing them. -/
def fixedPath : Layout (compareWith forward) where
  P := Closed.whole _
  candidates := ∅
  outside _ h := h.elim

/-- Use zero translations and a single prescribed comparison. -/
def data (z : ZMod 4 ⊗[ℤ] ℤ) : signs.Constants (compareWith forward) fixedPath (ZMod 4) :=
  ⟨fun _ => 0,fun _ => z⟩

/-- The trivial comparison satisfies all three sets of equations. -/
theorem accepted : (data 0).Valid := by
  refine ⟨fun _ => rfl,fun i _ => ?_,funext fun i => Empty.elim i⟩
  let b := (data 0).pad
  let u : ZMod 4 ⊗[ℤ] ℤ := (signs.extend (ZMod 4)).accumulate b forward
  change (0 : ZMod 4 ⊗[ℤ] ℤ) + (u - u) = 0
  rw [sub_self,zero_add]

/-- A change in the kernel may violate the fixed law. -/
theorem rejected : ¬ (data (two.val ⊗ₜ[ℤ] (1 : ℤ))).Valid := by
  intro h
  have e := h.law () trivial
  let b := (data (two.val ⊗ₜ[ℤ] (1 : ℤ))).pad
  let u : ZMod 4 ⊗[ℤ] ℤ := (signs.extend (ZMod 4)).accumulate b forward
  change two.val ⊗ₜ[ℤ] (1 : ℤ) + (u - u) = 0 at e
  rw [sub_self,add_zero] at e
  exact invisible.2 (by rw [insert_pure];exact e)

end FixedChart
end Test

end SHIGURE.AffineReduction
