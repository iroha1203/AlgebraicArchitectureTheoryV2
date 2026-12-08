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
  index : A.affineCover.I₀
  hom : Y ⟶ Spec (A.affineCover.X index)
  over : hom ≫ A.affineCover.f index = q

variable {Y : Scheme.{u}} {q : Y ⟶ T.left}

/-- The actual chart frame pulled to a test, using the original common
carrier as its endpoint. -/
noncomputable def chartFrameOn (leg : A.AffineChartLeg q)
    (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    Marked.freeModuleSheaf Y (P.rank z s) ≅
      (Scheme.Modules.pullback q).obj ((A.model z).str.carrier s) :=
  pullFreeFrame leg.hom (A.affineFrame leg.index z s) ≪≫
    moduleCompositionIso (A.affineCover.f leg.index) leg.hom q leg.over ((A.model z).str.carrier s)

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
  rw [A.affineFrame_shared a.index z s shared]
  exact pullFreeFrame_composition (A.affineCover.f a.index) a.hom a.over (A.sharedFrame z s shared)

private abbrev leftMap (r l : A.affineCover.I₀) :=
  pullback.fst (A.affineCover.f r) (A.affineCover.f l)

/-- The geometric affine chart pair with its base map. -/
abbrev chartOverlapBase (r l : A.affineCover.I₀) := leftMap A r l ≫ A.affineCover.f r

/-- The first leg on the original fiber product of charts. -/
noncomputable def chartOverlapLeft (r l : A.affineCover.I₀) :
    A.AffineChartLeg (A.chartOverlapBase r l) :=
  ⟨r, leftMap A r l, rfl⟩

/-- The second leg on the same original fiber product of charts. -/
noncomputable def chartOverlapRight (r l : A.affineCover.I₀) :
    A.AffineChartLeg (A.chartOverlapBase r l) :=
  ⟨l, pullback.snd (A.affineCover.f r) (A.affineCover.f l), pullback.condition.symm⟩

/-- The full transition GL on the original geometric overlap. -/
noncomputable def chartOverlapTransitionGL (r l : A.affineCover.I₀)
    (z : P.shape.Vertex) (s : (P.signature z).SortType) :=
  A.chartTransitionGL (A.chartOverlapLeft r l) (A.chartOverlapRight r l) z s

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
