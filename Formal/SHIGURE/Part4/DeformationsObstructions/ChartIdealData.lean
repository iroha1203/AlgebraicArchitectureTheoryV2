import Formal.SHIGURE.Part4.DeformationsObstructions.ChartVanish
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFactors

/-! # The universal face cochain with coefficients in the ideal of relations -/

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
variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
variable [Finite (Edge V)]

/-- The ideal of the generators, viewed over the original coefficient ring. -/
def includeIdeal : c.relations →ₗ[k] Ambient P K L S :=
  c.relations.subtype.restrictScalars k

/-- Every discrepancy coordinate belongs to the relation ideal.
For a fixed face this uses the law over the base of the chart. -/
def entry (v : c.Valid) (i : K.F) (j : Fin (Module.finrank k (P.A (K.tgt i)))) :
    c.relations := by
  refine ⟨Chart.read k (P.A (K.tgt i)) _ (c.polynomialDefect i) j,?_⟩
  by_cases h : i ∈ L.P.faces
  · rw [polynomial_fixed _ v i h,map_zero,Pi.zero_apply]
    exact c.relations.zero_mem
  · exact Ideal.subset_span (Set.mem_range_self (f := c.formula) ⟨⟨i,h⟩,j⟩)

/-- Realize the coordinates in the same tensor order as the relative
complex. The ideal has no freeness hypothesis. -/
def idealFaces (v : c.Valid) : (P.tensor c.relations).C2 K :=
  fun i => TensorProduct.comm k c.relations (P.A (K.tgt i))
    ((Chart.read k (P.A (K.tgt i)) c.relations).symm (c.entry v i))

/-- Reading back one coordinate gives the corresponding generator in the ideal. -/
theorem idealFaces_entry (v : c.Valid) (i : K.F) (j : Fin (Module.finrank k (P.A (K.tgt i)))) :
    Chart.read k (P.A (K.tgt i)) c.relations
      (TensorProduct.comm k _ _ (c.idealFaces v i)) j = c.entry v i j := by
  rw [idealFaces,← TensorProduct.comm_symm k c.relations (P.A (K.tgt i)),
    LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]

/-- The inclusion of the relation ideal recovers the universal discrepancy. -/
theorem recover_faces (v : c.Valid) :
    (Change.realize P c.includeIdeal).faces K (c.idealFaces v) = c.polynomialDefect := by
  funext i
  apply (Chart.read k (P.A (K.tgt i)) (Ambient P K L S)).injective
  funext j
  change Chart.read k (P.A (K.tgt i)) _ (c.includeIdeal.rTensor _
    (TensorProduct.comm k _ _ (c.idealFaces v i))) j = _
  rw [Chart.read_map,idealFaces_entry]
  rfl

end Constants
end Core

end SHIGURE.AffineReduction
