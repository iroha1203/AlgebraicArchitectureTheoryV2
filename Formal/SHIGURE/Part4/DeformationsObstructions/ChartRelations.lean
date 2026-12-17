import Formal.SHIGURE.Part4.DeformationsObstructions.ChartResidualLaw
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The relative algebra of the affine law in Section 12.4 -/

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
variable [Finite (Edge V)]

variable (P K L)

/-- A moving equation remembers the face and the target coordinate. -/
abbrev Equation :=
  Σ i : {i : K.F // i ∉ L.P.faces}, Fin (Module.finrank k (P.A (K.tgt i.val)))

variable {P K L}

/-- Each generator is read from the actual composed operations. -/
def formula (i : Equation P K L) : Ambient P K L S :=
  Chart.read k (P.A (K.tgt i.1.val)) _ (c.polynomialDefect i.1.val) i.2

/-- The ideal of all moving face equations. -/
def relations : Ideal (Ambient P K L S) := Ideal.span (Set.range c.formula)

/-- The coordinate ring relative to the fixed data. -/
abbrev Ring := Ambient P K L S ⧸ c.relations

/-- Individual polynomials are functions on the relative chart. -/
def project : Ambient P K L S →ₐ[S] c.Ring := Ideal.Quotient.mkₐ S c.relations

/-- Evaluating a generator is reading the corresponding discrepancy
in the original vertex basis. -/
theorem formula_apply (f : Ambient P K L S →ₐ[S] T) (i : Equation P K L) :
    f (c.formula i) =
      Chart.read k (P.A (K.tgt i.1.val)) T
        (P.residual K T (c.over T).face (c.ambientEquiv T f).val i.1.val) i.2 := by
  rw [← c.eval_defect T f,Chart.read_map]
  rfl

end Constants
end Core

end SHIGURE.AffineReduction
