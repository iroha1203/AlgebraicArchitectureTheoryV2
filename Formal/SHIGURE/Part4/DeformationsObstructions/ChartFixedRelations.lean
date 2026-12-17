import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedEval
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartInverse
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The relations defining the fixed coefficient ring of Section 12.4

## Implementation notes

Impose the linear face equations in the fixed ring itself since the
original linear parts may agree only after evaluation. The inverse
determinants of these given isomorphisms are already scalars, so
their equations use the actual inverses instead of extra variables.
Using all original inputs tests the linear maps on generators of
their scalar extensions, without assuming a faithful extension.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)
universe r s
variable (K : Cells.{w,t,r,s} V)
variable (L : Layout K)
namespace Constants
variable {P K L}
  [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)] (c : P.Constants K L B)

/-- Individual entries of the fixed laws, linear face comparisons,
three-cell equations and inverse determinant identities. -/
def equations : Set B :=
  {b | (∃ i a j, P.linearEntry K B i a j = b) ∨
       (∃ i ∈ L.P.faces, ∃ j, Chart.read k (P.A (K.tgt i)) B (c.defect i) j = b) ∨
       (∃ i j, Chart.read k (P.A (K.finish i)) B ((P.extend B).d2 K c.face i) j = b) ∨
       (∃ e, algebraMap k B (Chart.determinant (P.ρ e)) *
         algebraMap k B (Chart.inverse (P.ρ e)) - 1 = b)}

/-- The evaluation of one coordinate of the fixed affine law. -/
theorem defect_entry (i : K.F) (j : Fin (Module.finrank k (P.A (K.tgt i)))) :
    Chart.read k (P.A (K.tgt i)) R ((c.map π).defect i) j =
      π (Chart.read k (P.A (K.tgt i)) B (c.defect i) j) := by
  rw [map_defect]
  exact Chart.read_map k (P.A (K.tgt i)) π.toLinearMap (c.defect i) j

/-- The same specialization evaluates the signed three-cell comparison. -/
theorem script_entry (i : K.G) (j : Fin (Module.finrank k (P.A (K.finish i)))) :
    Chart.read k (P.A (K.finish i)) R ((P.extend R).d2 K (c.map π).face i) j =
      π (Chart.read k (P.A (K.finish i)) B ((P.extend B).d2 K c.face i) j) := by
  rw [map_coherent]
  exact Chart.read_map k (P.A (K.finish i)) π.toLinearMap _ j

end Constants
end Core

end SHIGURE.AffineReduction
