import Formal.SHIGURE.Part4.DeformationsObstructions.ChartConstantValid
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPolynomial
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Sigma

/-! # Coordinates of the fixed translations in Section 12.4 -/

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

/-- Fixed-edge variables and comparison variables are disjoint, even
when the chosen target and basis coordinate are the same. -/
abbrev Name :=
  (Σ e : L.P.edges, Fin (Module.finrank k (P.A e.val.2.1))) ⊕
    (Σ i : K.F, Fin (Module.finrank k (P.A (K.tgt i))))

variable [Finite (Edge V)] [Finite K.F]

/-- The polynomial ring before imposing the fixed equations. -/
abbrev FreeRing := Chart.Poly k (Name P K L)

variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
  (T : Type u) [CommRing T] [Algebra k T]

/-- Read all the coordinates of the fixed translations. -/
def entries (c : P.Constants K L T) : Name P K L → T
  | .inl ⟨e,j⟩ => Chart.read k (P.A e.val.2.1) T (c.edge e) j
  | .inr ⟨i,j⟩ => Chart.read k (P.A (K.tgt i)) T (c.face i) j

/-- Build a fixed family by assigning a scalar to every coordinate. -/
def assign (x : Name P K L → T) : P.Constants K L T where
  edge e := (Chart.read k (P.A e.val.2.1) T).symm (fun j => x (.inl ⟨e,j⟩))
  face i := (Chart.read k (P.A (K.tgt i)) T).symm (fun j => x (.inr ⟨i,j⟩))

/-- The universal fixed data, without the relations. -/
def generic : P.Constants K L (FreeRing P K L) :=
  assign P K L _ (Chart.variableAt k (Name P K L))

end Constants
end Core

end SHIGURE.AffineReduction
