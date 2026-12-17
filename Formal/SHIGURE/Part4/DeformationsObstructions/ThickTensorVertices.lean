import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSpread
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRetainPath

/-! # Vertex and edge coefficients for the full relative complex (Section 12.4) -/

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
variable (N : Type*) [AddCommGroup N] [Module k N]

/-- At full permission the differential condition is redundant. -/
theorem vertex_space : P.vertices K L Set.univ = vanishOn P.A L.P.vertices :=
  Submodule.ext fun b => P.vertices_all K L b

/-- Coefficient extension in degree zero at full permission. -/
def tensorVertices [Finite V] :
    (P.vertices K L Set.univ) ⊗[k] N ≃ₗ[k] (P.tensor N).vertices K L Set.univ :=
  ((LinearEquiv.ofEq _ _ (P.vertex_space K L)).rTensor N).trans
    ((relativeTensor P.A L.P.vertices N).trans
      (LinearEquiv.ofEq _ _ ((P.tensor N).vertex_space K L).symm))

/-- The vertex tensor map acts pointwise even along the fixed part. -/
theorem tensorVertices_pure [Finite V] (b : P.vertices K L Set.univ) (m : N) (x : V) :
    (P.tensorVertices K L N (b ⊗ₜ[k] m)).val x = b.val x ⊗ₜ[k] m :=
  relative_pure P.A L.P.vertices N (LinearEquiv.ofEq _ _ (P.vertex_space K L) b) m x

/-- Degree one is the product over the unlocked edges. -/
def tensorEdges [Finite (Edge V)] :
    (P.allowed K L Set.univ) ⊗[k] N ≃ₗ[k] (P.tensor N).allowed K L Set.univ :=
  relativeTensor (fun e : Edge V => P.A e.2.1) (locked K L Set.univ) N

/-- Degree one is evaluated at the target of each edge. -/
theorem tensorEdges_pure [Finite (Edge V)] (a : P.allowed K L Set.univ) (m : N) (e : Edge V) :
    (P.tensorEdges K L N (a ⊗ₜ[k] m)).val e = a.val e ⊗ₜ[k] m :=
  relative_pure (fun i : Edge V => P.A i.2.1) (locked K L Set.univ) N a m e

end Core

end SHIGURE.AffineReduction
