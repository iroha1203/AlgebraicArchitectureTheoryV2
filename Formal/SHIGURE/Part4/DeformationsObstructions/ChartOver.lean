import Formal.SHIGURE.Part4.DeformationsObstructions.ChartMoving

/-! # Changing test algebras in the relative affine chart -/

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

/-- A map of test algebras transports the prescribed data to the same
specialization of the fixed family. -/
theorem over_map : (c.over T).map (f.restrictScalars k) = c.over D := by
  have e : (f.restrictScalars k).comp (IsScalarTower.toAlgHom k S T) =
      IsScalarTower.toAlgHom k S D := AlgHom.ext fun a => f.commutes a
  rw [over,over,map_map,e]

/-- Compatibility of the fixed edge coefficients under specialization. -/
theorem over_edge (i : L.P.edges) :
    (f.restrictScalars k).toLinearMap.rTensor (P.A i.val.2.1) ((c.over T).edge i) =
      (c.over D).edge i :=
  congrArg (fun d => d.edge i) (c.over_map f)

/-- Specialization of all the fixed face comparisons. -/
theorem over_face :
    (Change.ofLinear P (f.restrictScalars k).toLinearMap).faces K (c.over T).face =
      (c.over D).face :=
  congrArg Constants.face (c.over_map f)

end Constants
end Core

end SHIGURE.AffineReduction
