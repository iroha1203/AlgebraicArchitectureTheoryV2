import Formal.SHIGURE.Part4.DeformationsObstructions.ChartIdealData

/-! # Relative closedness of the equations before taking the conormal module -/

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
variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
variable [Finite (Edge V)]

/-- Inclusion reflects equality at every vertex, even if the ideal
itself is not flat over the ground ring. -/
theorem include_injective (x : V) :
    Function.Injective ((Change.realize P c.includeIdeal).atVertex x) :=
  (Chart.faithful k (P.A x) c.includeIdeal
    (fun _ _ h => Subtype.ext h)).comp (TensorProduct.comm k _ _).injective

/-- The relation cochain vanishes on all fixed faces. -/
theorem ideal_relative (v : c.Valid) (i : K.F) (hi : i ∈ L.P.faces) :
    c.idealFaces v i = 0 := by
  apply c.include_injective (K.tgt i)
  rw [map_zero]
  exact (congrFun (c.recover_faces v) i).trans (c.polynomial_fixed v i hi)

/-- Three-cell relations already hold inside the ideal, by the
injectivity above and compatibility with both signed scripts. -/
theorem ideal_closed (v : c.Valid) : (P.tensor c.relations).d2 K (c.idealFaces v) = 0 := by
  funext i
  apply c.include_injective (K.finish i)
  rw [Change.d2,recover_faces,polynomial_closed _ v,Pi.zero_apply,Pi.zero_apply,map_zero]

end Constants
end Core

end SHIGURE.AffineReduction
