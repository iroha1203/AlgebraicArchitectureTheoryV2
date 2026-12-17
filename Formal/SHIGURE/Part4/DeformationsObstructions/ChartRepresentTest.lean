import Formal.SHIGURE.Part4.DeformationsObstructions.ChartRepresent
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartMovingTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickFaceTest

/-! # Testing the equations on the same partially fixed affine family -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
namespace Test
namespace MovingChart

attribute [local instance] loopsFinite free finite

/-- Choose exactly the comparison translating the first composite to the second. -/
def adjusted : signs.Constants (compareWith backward) layout ℤ :=
  ⟨fixed.edge,fun _ => signs.word ℤ maps backward 0 - signs.word ℤ maps forward 0⟩

/-- Changing the comparison never changes the prescribed edge. -/
def kept : adjusted.Extensions ℤ := given

/-- The data have no fixed face or three-cell conditions. -/
theorem valid (d : signs.Constants (compareWith backward) layout ℤ) : d.Valid :=
  ⟨agree,fun _ h => h.elim,funext fun i => i.elim⟩

/-- The original ambient point fails the law. -/
theorem fails : ¬ fixed.relations ≤ RingHom.ker (fixed.atFamily ℤ given) := by
  rw [Core.Constants.relations_iff _ _ (valid fixed),Core.Constants.atFamily,
    Equiv.apply_symm_apply]
  have e : fixed.over ℤ = fixed := fixed.map_id
  rw [congrArg Core.Constants.face e]
  exact law_without

/-- With the chosen comparison the same maps actually give a point. -/
theorem works : ∃ p : adjusted.Ring →ₐ[ℤ] ℤ,
    (adjusted.represent ℤ (valid adjusted) p).val.val = maps := by
  have e : adjusted.over ℤ = adjusted := adjusted.map_id
  have law : signs.Law (compareWith backward) ℤ (adjusted.over ℤ).face kept.val := by
    rw [congrArg Core.Constants.face e]
    exact law_with
  let m : adjusted.Models ℤ := ⟨kept,law⟩
  obtain ⟨p,h⟩ := (adjusted.represent ℤ (valid adjusted)).surjective m
  exact ⟨p,by rw [h]; rfl⟩

end MovingChart
end Test

end SHIGURE.AffineReduction
