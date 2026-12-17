import Formal.SHIGURE.Part4.DeformationsObstructions.ChartMoving

/-! # Recovering all the affine operations from the moving variables -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
universe r s
variable (K : Cells.{w,t,r,s} V)
variable (L : Layout K)
namespace Constants
variable {P K L} {S : Type u} [CommRing S] [Algebra k S]
  (c : P.Constants K L S)
  (T : Type u) [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]

/-- A prescribed translation is read from the fixed data. -/
theorem fill_apply_of_mem (b : Moving P K L → T) {e : Edge V} (h : e ∈ L.P.edges) :
    c.fill T b e = (c.over T).edge ⟨e,h⟩ := by
  classical
  exact dif_pos h

/-- The translation on a moving edge is reconstructed from its coordinates. -/
theorem fill_apply_of_notMem (b : Moving P K L → T) {e : Edge V} (h : e ∉ L.P.edges) :
    c.fill T b e = (Chart.read k (P.A e.2.1) T).symm (fun j => b ⟨⟨e,h⟩,j⟩) := by
  classical
  exact dif_neg h

/-- Realize the translations as actual affine maps, including on fixed edges. -/
def operations (b : Moving P K L → T) : c.Extensions T := by
  classical
  refine ⟨fun e => realize (P.ρ e) T (c.fill T b e),fun i => ?_⟩
  rw [values,realize_zero,c.fill_apply_of_mem T b i.property]

/-- Evaluating the constructed operations at zero recovers the filled translations. -/
theorem values_operations (b : Moving P K L → T) :
    P.values T (c.operations T b).val = c.fill T b :=
  funext fun e => realize_zero (P.ρ e) T _

/-- A fixed edge has the required value, and a moving one is recovered
by the basis isomorphism. -/
theorem fill_record (g : c.Extensions T) : c.fill T (c.record T g) = P.values T g.val := by
  classical
  funext e
  by_cases h : e ∈ L.P.edges
  · rw [c.fill_apply_of_mem T _ h]
    exact (g.property ⟨e,h⟩).symm
  · rw [c.fill_apply_of_notMem T _ h]
    exact (Chart.read k (P.A e.2.1) T).symm_apply_apply (P.values T g.val e)

/-- Reading after construction recovers every free variable. -/
theorem record_operations (b : Moving P K L → T) : c.record T (c.operations T b) = b := by
  classical
  funext i
  rcases i with ⟨⟨e,h⟩,j⟩
  rw [record,values_operations,c.fill_apply_of_notMem T _ h,LinearEquiv.apply_symm_apply]

/-- All of the original affine maps are recovered with their specified core. -/
def edgeEquiv : (Moving P K L → T) ≃ c.Extensions T where
  toFun := c.operations T
  invFun := c.record T
  left_inv := c.record_operations T
  right_inv g := by
    apply Subtype.ext
    funext e
    apply (translation (P.ρ e) T).injective
    exact congrFun ((c.values_operations T _).trans (c.fill_record T g)) e

end Constants
end Core

end SHIGURE.AffineReduction
