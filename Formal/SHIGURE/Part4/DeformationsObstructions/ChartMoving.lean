import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedNames

/-! # The free edge coordinates of the relative chart

## Implementation notes

Use every edge outside the fixed part as an independent variable
for the full lifting problem. The translations on fixed edges come
from the base algebra even when they do not descend to k. Parametrizing
all edges and discarding fixed variables afterwards would leave
unwanted derivation coordinates in the ambient presentation.
-/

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

/-- Specialize the given data along the entire tower of scalars. -/
def over : P.Constants K L T := c.map (IsScalarTower.toAlgHom k S T)

/-- Actual maps on *all* edges. Only the fixed edges are prescribed here. -/
abbrev Extensions := {f : P.Family T // ∀ i : L.P.edges,
  P.values T f i.val = (c.over T).edge i}

variable (P K L)

/-- Each moving translation has a coordinate at its own target. -/
abbrev Moving :=
  Σ e : {e : Edge V // e ∉ L.P.edges}, Fin (Module.finrank k (P.A e.val.2.1))

/-- The ambient ring, before imposing any moving equations. -/
abbrev Ambient (S : Type u) [CommRing S] := Chart.Poly S (Moving P K L)

variable {P K L} [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]

/-- Record only the unprescribed components. -/
def record (g : c.Extensions T) : Moving P K L → T :=
  fun i => Chart.read k (P.A i.1.val.2.1) T (P.values T g.val i.1.val) i.2

/-- Keep the prescribed coefficients and fill the other entries independently. -/
def fill (b : Moving P K L → T) : (P.extend T).Values := by
  classical
  exact fun e => if h : e ∈ L.P.edges then (c.over T).edge ⟨e,h⟩
    else (Chart.read k (P.A e.2.1) T).symm (fun j => b ⟨⟨e,h⟩,j⟩)

end Constants
end Core

end SHIGURE.AffineReduction
