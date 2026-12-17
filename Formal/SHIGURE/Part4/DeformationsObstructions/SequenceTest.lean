import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceData
import Mathlib.Data.ZMod.Basic

/-! # Testing all protocol stages in characteristic two -/

noncomputable section
namespace SHIGURE.Alternating
open CategoryTheory SemanticChanges.AffineProtocol
universe u v w
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]


namespace Test

/-- Doubling vanishes in characteristic two. -/
theorem binary : diff (ZMod 2) (input (ZMod 2)) = input (ZMod 2) := by
  funext n
  change input (ZMod 2) n - 2 * input (ZMod 2) (n+1) = _
  rw [show (2 : ZMod 2) = 0 by decide,zero_mul,sub_zero]

/-- This solution preserves all primitive operations and the observation. -/
def binaryArrow : fixedModel (ZMod 2) (fun _ => 0) ⟶ fixedModel (ZMod 2) (input (ZMod 2)) :=
  (arrows _).symm ⟨_,(solution _).mpr binary⟩

/-- The zero translation fails already at the first stage. -/
theorem zero_fails : ¬ IsSolution (fun _ => 0) (input (ZMod 2)) (fun _ => 0) := by
  intro h
  have e := h 0
  exact (by decide : ¬ (0 : ZMod 2) - 2 * 0 = 1 - 0) e

end Test

end SHIGURE.Alternating
