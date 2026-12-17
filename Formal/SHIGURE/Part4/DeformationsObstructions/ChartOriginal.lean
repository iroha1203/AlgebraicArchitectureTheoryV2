import Formal.SHIGURE.Part4.DeformationsObstructions.ChartReduction
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartSpecified

/-! # The point over the original operation in Section 12.4 -/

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

variable {T} {D : Type u} [CommRing D] [Algebra k D] [Algebra S D]
  [IsScalarTower k S D] (f : T →ₐ[S] D)
namespace Comparison
variable {c} {a : (P.extend T).C2 K}
  (src : P.Source (f.restrictScalars k) K a)
  (idn : c.over T = src.constants L)

include idn in
/-- The fixed coefficients on the smaller ring are the specified
reductions, including the comparison at each moving face. -/
theorem original_data :
    c.over D = (src.constants L).map (f.restrictScalars k) := by
  rw [← idn,c.over_map]

/-- Reference lifts need not solve the face equations. -/
def reference : c.Extensions T := by
  refine ⟨src.family,fun i => ?_⟩
  rw [idn]
  rfl

/-- The original operations themselves determine a model over the
smaller algebra. Only their given law is used. -/
def original : c.Models D := by
  have e := original_data f src idn
  refine ⟨⟨src.original,fun i => ?_⟩,?_⟩
  · rw [e]
    exact ((reduces_iff _ _ _ _).mp (src.lift i.val).property).symm
  · rw [congrArg Constants.face e]
    exact src.law

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
