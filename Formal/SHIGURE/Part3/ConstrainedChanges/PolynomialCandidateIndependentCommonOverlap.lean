import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedCharts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedCarrierGL

/-!
# Actual independent chart transitions in common pullback frames

## Implementation notes

Represent a test of the literal overlap by its two maps to the original affine charts and their
common map to the base. Both frame pullbacks then compare in the same original carrier. Choosing
an independent overlap frame would insert an additional frame comparison on each leg.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
open PolynomialRealizations RealizationFamilies SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise.RawPairwiseGL PolynomialCandidateComparisonFrames

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)

/-- An actual test scheme over the original base with a specified leg through
one of the independent affine presentation charts. -/
structure AffineChartLeg {Y : Scheme.{u}} (q : Y ⟶ T.left) where
  chart : A.FramedAffineChart
  hom : Y ⟶ Spec chart.ring
  over : hom ≫ chart.map = q

variable {Y : Scheme.{u}} {q : Y ⟶ T.left}

/-- The actual chart frame pulled to a test, using the original common
carrier as its endpoint. -/
noncomputable def chartFrameOn (leg : A.AffineChartLeg q)
    (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    Marked.freeModuleSheaf Y (P.rank z s) ≅
      (Scheme.Modules.pullback q).obj ((A.model z).str.carrier s) :=
  pullFreeFrame leg.hom (leg.chart.frame z s) ≪≫
    moduleCompositionIso leg.chart.map leg.hom q leg.over ((A.model z).str.carrier s)

/-- The actual overlap is the identity on the one common global carrier.
Its coordinates read both original chart frames. -/
noncomputable def chartTransitionGL (a b : A.AffineChartLeg q)
    (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    Matrix.GeneralLinearGroup (Fin (P.rank z s)) Γ(Y, ⊤) :=
  framedCarrierIsoEquiv (A.chartFrameOn a z s) (A.chartFrameOn b z s) (Iso.refl _)

/-- The unit law on any common test, including the diagonal test. -/
theorem chartTransitionGL_refl (a : A.AffineChartLeg q)
    (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    A.chartTransitionGL a a z s = 1 := by
  let F := A.chartFrameOn a z s
  change RealizationFamilies.Quotient.freeSheafAutomorphismMulEquiv Y (P.rank z s)
    (F ≪≫ Iso.refl _ ≪≫ F.symm) = 1
  rw [Iso.refl_trans, Iso.self_symm_id]
  exact map_one _

/-- The triple law in the original common pulled carrier, for all compatible
test maps and hence the geometric triple overlap itself. -/
theorem chartTransitionGL_comp (a b c : A.AffineChartLeg q)
    (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    A.chartTransitionGL b c z s * A.chartTransitionGL a b z s =
      A.chartTransitionGL a c z s := by
  unfold chartTransitionGL
  rw [framedCarrierIsoEquiv_comp, Iso.trans_refl]

/-- Both legs read the prescribed original shared frame over the common base
map, including on the actual chart overlap. -/
theorem chartFrameOn_shared (a : A.AffineChartLeg q)
    (z : P.shape.Vertex) (s : (P.signature z).SortType) (shared : IsOriginalSharedSort P z s) :
    A.chartFrameOn a z s = pullFreeFrame q (A.sharedFrame z s shared) := by
  unfold chartFrameOn
  rw [a.chart.frame_shared z s shared]
  exact pullFreeFrame_composition a.chart.map a.hom a.over (A.sharedFrame z s shared)

/-- The geometric pair of original affine charts with its base map. -/
abbrev chartOverlapBase (a b : A.FramedAffineChart) :=
  pullback.fst a.map b.map ≫ a.map

/-- The first projection from the original fiber product of charts. -/
noncomputable def chartOverlapLeft (a b : A.FramedAffineChart) :
    A.AffineChartLeg (A.chartOverlapBase a b) :=
  ⟨a, pullback.fst a.map b.map, rfl⟩

/-- The second projection from the same original fiber product. -/
noncomputable def chartOverlapRight (a b : A.FramedAffineChart) :
    A.AffineChartLeg (A.chartOverlapBase a b) :=
  ⟨b, pullback.snd a.map b.map, pullback.condition.symm⟩

/-- The full transition GL on the original geometric overlap. -/
noncomputable def chartOverlapTransitionGL (a b : A.FramedAffineChart)
    (z : P.shape.Vertex) (s : (P.signature z).SortType) :=
  A.chartTransitionGL (A.chartOverlapLeft a b) (A.chartOverlapRight a b) z s

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
