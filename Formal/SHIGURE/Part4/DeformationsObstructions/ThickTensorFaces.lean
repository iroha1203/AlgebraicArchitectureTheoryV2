import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSpread

/-! # Face and three-cell coefficients after tensoring (Section 12.4) -/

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

/-- The fixed faces impose zero coordinates before and after tensoring. -/
def tensorFaces [Finite K.F] :
    (P.faces K L) ⊗[k] N ≃ₗ[k] (P.tensor N).faces K L :=
  relativeTensor (fun i : K.F => P.A (K.tgt i)) L.P.faces N

/-- Extension acts on the discrepancy at the common target. -/
theorem tensorFaces_pure [Finite K.F] (a : P.faces K L) (m : N) (i : K.F) :
    (P.tensorFaces K L N (a ⊗ₜ[k] m)).val i = a.val i ⊗ₜ[k] m :=
  relative_pure (fun j : K.F => P.A (K.tgt j)) L.P.faces N a m i

/-- The degree-three relative group commutes with extension by N. -/
def tensorTriples [Finite K.G] :
    (P.triples K L) ⊗[k] N ≃ₗ[k] (P.tensor N).triples K L :=
  relativeTensor (fun i : K.G => P.A (K.finish i)) L.P.triples N

/-- Extension acts at the common endpoint of the two scripts. -/
theorem tensorTriples_pure [Finite K.G] (a : P.triples K L) (m : N) (i : K.G) :
    (P.tensorTriples K L N (a ⊗ₜ[k] m)).val i = a.val i ⊗ₜ[k] m :=
  relative_pure (fun j : K.G => P.A (K.finish j)) L.P.triples N a m i

end Core

end SHIGURE.AffineReduction
