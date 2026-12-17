import Formal.SHIGURE.Part4.Ariadne.NetworkDualAlways
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientLinear

/-! # The one-dimensional obstruction space of Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (x y : F)
local notation "R" => ops true x y
local notation "T" => selection R R
local notation "σ" => scalar R R

/-- The difference of the two face entries on the actual relative space. -/
def difference : Space.G2 F design.P T →ₗ[F] F :=
  (LinearMap.snd F F F - LinearMap.fst F F F).comp (facesLine true x y).toLinearMap

/-- Each obstruction value occurs as the class of (0,t). -/
theorem difference_onto : Function.Surjective (difference x y) := by
  intro t
  refine ⟨(facesLine true x y).symm (0,t), ?_⟩
  change ((facesLine true x y) _).2 - ((facesLine true x y) _).1 = _
  rw [LinearEquiv.apply_symm_apply, sub_zero]

/-- The image of D is exactly the diagonal. -/
theorem difference_kernel :
    LinearMap.ker (difference x y) = LinearMap.range (Demand.D F design T σ) := by
  ext w
  rw [LinearMap.mem_ker]
  change (facesLine true x y w).2 - (facesLine true x y w).1 = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    refine ⟨fromPair true x y ((facesLine true x y w).1, 0), ?_⟩
    apply (facesLine true x y).injective
    rw [core_pair]
    exact Prod.ext rfl h.symm
  · rintro ⟨a,rfl⟩
    rw [core_matrix]
    rfl

/-- The obstruction quotient in Theorem 11.8 is a line. -/
def obstructionLine : Demand.O F design T σ ≃ₗ[F] F :=
  (Submodule.quotEquivOfEq _ _ (difference_kernel x y).symm).trans
    ((difference x y).quotKerEquivOfSurjective (difference_onto x y))

/-- The actual quotient map is (r₁,r₂) ↦ r₂-r₁ under this identification. -/
theorem obstruction_project (w : Space.G2 F design.P T) :
    obstructionLine x y (Demand.project F design T σ w) =
      (facesLine true x y w).2 - (facesLine true x y w).1 := rfl

end SHIGURE.Ariadne.Network
