import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedCounitTest
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedTestReadoutTransport

/-! # The actual test reads back every original chart coefficient

## Implementation notes

The recovery of primitive coefficients uses the vertex isomorphisms.
For the rectangular maps the same two endpoint isomorphisms must satisfy
a mixed square. The retained columns use the very same target counits.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open IndependentMarkedDiagram
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {U : Scheme.AffineOpenCover.{u,u} T.left}
    (B : FramedNativeAtlas P (affineAtlasCover U)) (law : B.native.Laws)
    (shared : ∀ r : U.I₀, B.Shared r) (marks : ∀ r : U.I₀, B.chartFixedIsos T r)
    (fixed : ∀ f : P.FixedBlock, PolynomialFixedReductCompatible (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
      (P.degree (P.fixedVertex f)).toSheaf (affineAtlasCover U) (B.native.vertex (P.fixedVertex f))
      (originalFixedSource P T f) ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      (fun r => marks r f))
    (common : ∀ (z : P.shape.Vertex) (s : (P.signature z).SortType), IsOriginalSharedSort P z s →
      PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
        (B.native.vertex z) s (Marked.freeModuleSheaf T.left (P.rank z s))
        (freeModuleSheaf_quasiCoherent T.left (P.rank z s)) (B.chartFreeMark (U := U) z s))
    (sections : ∀ p : P.Parameter, ParameterDatumCompatible (affineAtlasCover U)
      (polynomialCarrierDescentData (P.theory (P.parameterVertex p))
        (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf (affineAtlasCover U)
        (B.native.vertex (P.parameterVertex p)) (P.parameterSort p)) (fun r => B.param r p))


/-- In Theorem 8.6 the mixed overlap supplies the square for this recovery lemma, even for
rectangular arrows.
The two C2 carrier isomorphisms recover each chart map. -/
private theorem native_edge_square (r : U.I₀) (e : P.shape.Edge) (s : (P.signature e.1).SortType) :
    (Scheme.Modules.pullback (U.f r)).map ((B.native.descendedChange law e).onSort s) ≫
        (polynomialDescendedLocalCarrierIso (P.equation e.2.1) (P.rank e.2.1) (P.degree e.2.1).toSheaf
          (affineAtlasCover U) (B.native.vertex e.2.1) r ((P.interpretation e).onSort s)).hom =
      (polynomialDescendedLocalCarrierIso (P.equation e.1) (P.rank e.1) (P.degree e.1).toSheaf
        (affineAtlasCover U) (B.native.vertex e.1) r s).hom ≫ (B.edge r e).onSort s := by
  have h := (B.native.descendedChange_recovers law e r s).trans
    (polynomialMixedNormalizedLocalChange_onSort (P.equation e.1) (P.equation e.2.1)
      (P.rank e.1) (P.rank e.2.1) (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf
      (affineAtlasCover U) (B.native.vertex e.1) (B.native.vertex e.2.1)
      (P.interpretation e) (B.native.edge e) r s)
  let v := polynomialDescendedLocalCarrierIso (P.equation e.2.1) (P.rank e.2.1) (P.degree e.2.1).toSheaf
    (affineAtlasCover U) (B.native.vertex e.2.1) r ((P.interpretation e).onSort s)
  refine (congrArg (fun g => g ≫ v.hom) h).trans ?_
  simp only [v, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- This extraction lemma for Theorem 8.6 uses the mixed squares and the matching retained
sections on overlaps.
The actual framed comparison identifies the entire coefficient array
over the global sections of each affine member. -/
theorem counitTest_readout (r : U.I₀) :
    ((B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections).framedExtraTest
      (B.counitTest (T := T) (U := U) law shared marks fixed common sections r)).readout =
        (B.localTestData r).readout := by
  let V := affineAtlasCover U
  let e (z : P.shape.Vertex) := polynomialDescendedLocalModelIso (P.equation z) (P.rank z)
    (P.degree z).toSheaf V (B.native.vertex z) r
  have onSort (z : P.shape.Vertex) (s : (P.signature z).SortType) :=
    polynomialDescendedLocalModelIso_onSort (P.equation z) (P.rank z) (P.degree z).toSheaf V
      (B.native.vertex z) r s
  refine FramedTestData.readout_eq_of_framed_iso _ _ e ?_ ?_ ?_
  · intro z s
    dsimp only [e]
    rw [onSort z s]
    let c := polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf V
      (B.native.vertex z) r s
    change ((B.frame r z s).hom ≫ c.inv) ≫ c.hom = (B.frame r z s).hom
    rw [Category.assoc, c.inv_hom_id, Category.comp_id]
  · intro a s
    dsimp only [e]
    rw [onSort a.1 s, onSort a.2.1 ((P.interpretation a).onSort s)]
    exact B.native_edge_square law r a s
  · intro p
    dsimp only [e]
    rw [onSort (P.parameterVertex p) (P.parameterSort p)]
    let a := freeModuleSheafPullbackIso (U.f r) 1
    have h := B.gluedParameter_recovers p (sections p) r
    exact (Category.assoc _ _ _).trans ((congrArg (fun f => a.inv ≫ f) h).trans (a.inv_hom_id_assoc _))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
