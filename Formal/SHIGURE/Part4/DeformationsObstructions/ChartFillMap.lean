import Formal.SHIGURE.Part4.DeformationsObstructions.ChartAmbient
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartOver

/-! # Specializing the ambient affine operations of Section 12.4 -/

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
variable {T} {D : Type u} [CommRing D] [Algebra k D] [Algebra S D]
  [IsScalarTower k S D] (f : T →ₐ[S] D)

/-- Substitution leaves the prescribed part fixed and substitutes each
independent variable on the remaining edges. -/
theorem fill_map (b : Moving P K L → T) :
    (Change.ofLinear P (f.restrictScalars k).toLinearMap).edges (c.fill T b) =
      c.fill D (f ∘ b) := by
  classical
  funext e
  change (f.restrictScalars k).toLinearMap.rTensor (P.A e.2.1) (c.fill T b e) = _
  by_cases h : e ∈ L.P.edges
  · rw [c.fill_apply_of_mem T b h,c.fill_apply_of_mem D _ h]
    exact c.over_edge f ⟨e,h⟩
  · rw [c.fill_apply_of_notMem T b h,c.fill_apply_of_notMem D _ h,Chart.write_map]
    rfl

variable [Finite (Edge V)]

/-- The actual translations commute with arbitrary change of test algebra. -/
theorem ambient_map (g : Ambient P K L S →ₐ[S] T) :
    (Change.ofLinear P (f.restrictScalars k).toLinearMap).edges
      (P.values T ((c.ambientEquiv T) g).val) =
    P.values D ((c.ambientEquiv D) (f.comp g)).val := by
  change (Change.ofLinear P (f.restrictScalars k).toLinearMap).edges
      (P.values T (c.operations T (fun i => g (Chart.variableAt S (Moving P K L) i))).val) =
    P.values D (c.operations D (fun i => (f.comp g) (Chart.variableAt S (Moving P K L) i))).val
  rw [values_operations,values_operations,fill_map]
  rfl

end Constants
end Core

end SHIGURE.AffineReduction
