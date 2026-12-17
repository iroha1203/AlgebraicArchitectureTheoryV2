import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedVanish

/-! # The ground ring of the relative affine chart of Section 12.4 -/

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
variable [Finite (Edge V)] [Finite K.F] [∀ x, Module.Free k (P.A x)]
  [∀ x, Module.Finite k (P.A x)]

/-- Relations on the universal fixed translations. -/
def ideal : Ideal (FreeRing P K L) := Ideal.span (generic P K L).equations

/-- The base of the relative chart. -/
abbrev FixedRing := FreeRing P K L ⧸ ideal P K L

/-- Restrict the ambient polynomial functions to this base. -/
def quotient : FreeRing P K L →ₐ[k] FixedRing P K L :=
  Ideal.Quotient.mkₐ k (ideal P K L)

/-- The fixed coefficients over their own ring. -/
def universal : P.Constants K L (FixedRing P K L) := (generic P K L).map (quotient P K L)

/-- The equations hold before choosing any particular lift. -/
theorem universal_valid : (universal P K L).Valid := by
  apply (vanish_iff (quotient P K L) (generic P K L)).mp
  intro z hz
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hz)

end Constants
end Core

end SHIGURE.AffineReduction
