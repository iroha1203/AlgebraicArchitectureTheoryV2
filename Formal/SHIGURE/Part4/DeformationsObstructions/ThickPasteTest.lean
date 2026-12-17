import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCoherence
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickWordTest

/-! # Two distinct face comparisons on a single three-cell -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver

namespace Test

/-- The two names give separate comparison arrows on the same empty path. -/
def twoFaces : Faces.{0,0,0} Unit where
  F := Bool
  src _ := ()
  tgt _ := ()
  left _ := .nil
  right _ := .nil

/-- A single positive step on the specified face. -/
def single (i : Bool) : Script twoFaces (.nil : Path () ()) .nil :=
  @Quiver.Path.cons _ (twoFaces.steps () ()) _ _ _
    (@Quiver.Path.nil _ (twoFaces.steps () ()) (.nil : Path () ()))
    (Step.positive (D := twoFaces) i (.nil : Path () ()) (.nil : Path () ()))

/-- Use a different comparison on each side of the three-cell. -/
def parallel : Cells.{0,0,0,0} Unit where
  toFaces := twoFaces
  G := Unit
  start _ := ()
  finish _ := ()
  initial _ := .nil
  final _ := .nil
  upper _ := single true
  lower _ := single false

/-- Matching translations make the whole three-cell commute. -/
theorem matching : signs.Coherent parallel ℤ maps 0 := by
  rw [signs.coherent_iff,map_zero]

/-- The upper face carries one and the lower face zero. -/
def unequal : (signs.extend ℤ).C2 parallel :=
  fun i => cond i ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) 0

/-- Changing only the upper translation changes the composite. -/
theorem mismatch : ¬ signs.Coherent parallel ℤ maps unequal := by
  rw [signs.coherent_iff]
  intro h
  have e := congrFun h ()
  change ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ) + 0) - (0 + 0) = 0 at e
  rw [add_zero,add_zero,sub_zero] at e
  have q := congrArg (TensorProduct.lid ℤ ℤ) e
  rw [lid_tmul,one_smul,map_zero] at q
  exact one_ne_zero q

end Test

end SHIGURE.AffineReduction
