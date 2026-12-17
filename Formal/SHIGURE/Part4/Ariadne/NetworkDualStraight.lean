import Formal.SHIGURE.Part4.Ariadne.NetworkDualAlways
import Formal.SHIGURE.Part4.Ariadne.NetworkCountSigns

/-! # Invertibility of the changed block in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (x y : F)
local notation "R" => ops false x y
local notation "T" => selection R R
local notation "σ" => scalar R R

/-- The changed matrix with rows (1,0) and (1,2) has an explicit inverse. -/
def changedBlock : (F × F) ≃ₗ[F] F × F where
  toFun a := (a.1, a.1 + 2 * a.2)
  invFun b := (b.1, 2 * (b.2 - b.1))
  left_inv a := by simp [twice]
  right_inv b := by simp [twice]
  map_add' a b := by
    refine Prod.ext rfl ?_
    change a.1 + b.1 + 2 * (a.2 + b.2) = (a.1 + 2 * a.2) + (b.1 + 2 * b.2)
    rw [mul_add]
    abel
  map_smul' r a := by
    refine Prod.ext rfl ?_
    change r * a.1 + 2 * (r * a.2) = r * (a.1 + 2 * a.2)
    rw [mul_add, mul_left_comm (2 : F) r]

/-- The actual always allowed map covers the whole relative face space. -/
theorem changed_onto : Function.Surjective (Demand.D F design T σ) := by
  intro w
  let a := changedBlock.symm (facesLine false x y w)
  refine ⟨fromPair false x y (a.1,a.2), ?_⟩
  apply (facesLine false x y).injective
  rw [core_pair]
  exact changedBlock.apply_symm_apply _

/-- In the changed system the whole obstruction space is zero. -/
theorem changed_zero : Subsingleton (Demand.O F design T σ) := by
  have h : ∀ u : Demand.O F design T σ, u = 0 := by
    intro u
    obtain ⟨w,rfl⟩ := (LinearMap.range (Demand.D F design T σ)).mkQ_surjective u
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact changed_onto x y w
  exact ⟨fun a b => (h a).trans (h b).symm⟩

end SHIGURE.Ariadne.Network
