import Formal.SHIGURE.Part4.DeformationsObstructions.ChartSpecialize
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPath
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartScript
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRetainPath

/-! # The fixed coefficients in the chart of Section 12.4

## Implementation notes

Only the fixed edges have prescribed translations. The zero extension
makes the differential available on the full graph. The lemma defect_eq
uses closure of the fixed part to prove independence of this extension.
Linear agreement is imposed over the target algebra, since it can fail
over the original base even when all target equations hold.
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
variable (T : Type u) [CommRing T] [Algebra k T]

/-- Exactly the fixed translations, including comparisons on all faces. -/
structure Constants where
  /-- A translation for each fixed edge. -/
  edge : ∀ e : L.P.edges, (P.extend T).A e.val.2.1
  /-- Every comparison translation is given, including on moving faces. -/
  face : (P.extend T).C2 K

namespace Constants
variable {P K L T} (c : P.Constants K L T)

/-- Complete the fixed edges by zero to write the equations on fixed faces. -/
def pad : (P.extend T).Values := by
  classical
  exact fun e => if h : e ∈ L.P.edges then c.edge ⟨e,h⟩ else 0

/-- Keep the original value on the fixed part. -/
theorem pad_apply (e : Edge V) (h : e ∈ L.P.edges) :
    c.pad e = c.edge ⟨e,h⟩ := by
  classical
  exact dif_pos h

/-- The translation law to impose on a fixed face. -/
def defect : (P.extend T).C2 K := c.face + (P.extend T).d1 K c.pad

/-- The three families of equations on the constants. -/
structure Valid : Prop where
  /-- Agreement of the linear parts on all faces. -/
  aligned : (P.extend T).Aligned K
  /-- The translation equation on fixed faces. -/
  law : ∀ i ∈ L.P.faces, c.defect i = 0
  /-- Compatibility on all three-cells. -/
  coherent : (P.extend T).d2 K c.face = 0

/-- Padding is immaterial along the two paths of a fixed face. -/
theorem defect_eq (h : (P.extend T).Values)
    (e : ∀ i : L.P.edges, h i.val = c.edge i) (i : K.F) (hi : i ∈ L.P.faces) :
    c.defect i = (c.face + (P.extend T).d1 K h) i := by
  have a : h - c.pad ∈ (P.extend T).allowed K L Set.univ := by
    rw [allowed_all]
    intro j hj
    rw [Pi.sub_apply,c.pad_apply j hj,← e,sub_self]
  have q := (P.extend T).d1_mem K L Set.univ _ a i hi
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at q
  rw [defect,Pi.add_apply,Pi.add_apply,q]

end Constants
end Core

end SHIGURE.AffineReduction
