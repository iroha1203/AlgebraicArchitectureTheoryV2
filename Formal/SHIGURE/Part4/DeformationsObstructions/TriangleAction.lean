import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleConstant
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleLift

/-! # The first-order fiber of a section in Example 12.14 -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite Conormal SiteCech.Kernel
variable (s : (((law eta).generated J).quotient J).obj (op W))

/-- The original fiber of the ring projection in (12.6). -/
abbrev solutions :=
  Fiber (additiveMap ((law eta).pi J (sheaf Ring))) (W := W) s

/-- Transport the action in Theorem 12.13 to the basis η. -/
def action : AddTorsor (ZMod 2) (solutions s) :=
  ((law eta).kernel J (sheaf Ring)).action globalLine (lifts eta s)

/-- Global additive sections of the first thickening. -/
abbrev Thick := (additive ((((law eta).generated J).square J).quotient J)).obj (op W)

/-- The actual image of the global infinitesimal. -/
def infinitesimal : Thick :=
  ((((law eta).generated J).square J).project J).app (op W) (const W eta)

/-- Translation by one is literally addition of the image of η. -/
theorem translation (x : solutions s) :
    ((action s).vadd 1 x).val = x.val + infinitesimal :=
  congrArg (fun a : Thick => x.val + a) (constant_one W)

/-- The two translates of any solution exhaust its fiber. -/
theorem exactly_two (x : solutions s) :
    (action s).vadd 1 x ≠ x ∧ ∀ y : solutions s, y = x ∨ y = (action s).vadd 1 x := by
  letI := action s
  constructor
  · intro h
    have a : (1 : ZMod 2) +ᵥ x = x := h
    have b := vadd_vsub (1 : ZMod 2) x
    rw [a,vsub_self] at b
    exact zero_ne_one b
  · intro y
    have a : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have b := vsub_vadd y x
    rcases a (y -ᵥ x) with h|h
    · rw [h,zero_vadd] at b
      exact Or.inl b.symm
    · rw [h] at b
      exact Or.inr b.symm

end SHIGURE.Triangle
