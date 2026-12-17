import Formal.SHIGURE.Part4.DeformationsObstructions.ChartResidual

/-! # The fixed faces and three-cell relations of the ambient chart -/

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

/-- With valid fixed data the prescribed faces vanish identically,
including before imposing any of the other equations. -/
theorem fixed_zero (v : c.Valid) (g : c.Extensions T) (i : K.F) (h : i ∈ L.P.faces) :
    P.residual K T (c.over T).face g.val i = 0 := by
  rw [residual_eq,← (c.over T).defect_eq _ g.property i h]
  exact (c.valid_map (IsScalarTower.toAlgHom k S T) v).law i h

variable [Finite (Edge V)]

/-- Thus the ambient residual is relative. -/
theorem polynomial_fixed (v : c.Valid) (i : K.F) (h : i ∈ L.P.faces) :
    c.polynomialDefect i = 0 :=
  c.fixed_zero _ v c.universalFamily i h

/-- The universal syzygy is a polynomial identity, before passing to
the quotient by the face equations. -/
theorem polynomial_closed (v : c.Valid) :
    (P.extend (Ambient P K L S)).d2 K c.polynomialDefect = 0 := by
  have w := c.valid_map (IsScalarTower.toAlgHom k S (Ambient P K L S)) v
  rw [polynomialDefect,residual_eq,map_add,Core.d2_d1 _ _ w.aligned,add_zero]
  exact w.coherent

end Constants
end Core

end SHIGURE.AffineReduction
