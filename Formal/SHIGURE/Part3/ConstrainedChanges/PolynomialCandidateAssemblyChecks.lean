import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedWords

/-! # The domain of the marked assembly

## Implementation notes

Check the chart equations and primitive comparisons against the
given entries. The original C2 data are used only after checking
the computed model. No global diagram occurs in the domain.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open SchemeDescent AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open MvPolynomial

open IndependentMarkedDiagram PolynomialCandidatePointPairwise
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise.RawPairwiseGL

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))}
    (decl : OriginalExtraCoordinates P T)

/-- Definition 8.5. Check the actual equalities and prescribed
values on the chart, including every supplied inverse. -/
def EntryTests (d : FramedTransitions P T) (r : d.U.I₀)
    (x : RawLocalEntries P (d.U.X r)) : Prop :=
  letI : Algebra k (d.U.X r) := (extraTestScalarMap (T := T) (d.U.f r)).toAlgebra
  (∀ i, aeval x.1.coordinates (P.extraEquation i) = 0) ∧
  (∀ j, x.2.1 j * aeval x.1.coordinates (P.unitValue j) = 1) ∧
  (∀ i (h : i ∈ decl.labels), x.1.coordinates i =
    (Scheme.ΓSpecIso (d.U.X r)).commRingCatIsoToRingEquiv
      ((d.U.f r).appTop.hom (decl.value ⟨i, h⟩)))

/-- Definition 8.5 and Proposition 7.9. The core checks the Law,
generator and relation coefficients on the supplied data. Each
fixed comparison must have exactly the computed GL entries.
The four compatibility tests are on the chosen overlaps. -/
def AssemblyChecks (x : FramedEntries P T) : Prop :=
  let U := x.1.U
  (∀ r, EntryTests decl x.1 r (x.2 r)) ∧
  ∃ core : ∀ r : U.I₀, ExplicitChartCore P (U.X r),
    (∀ r, (core r).data = (x.2 r).1) ∧
    ∃ eq : ∀ r z, (core r).modelOn (fun v s => ((x.1.vertex v).obj r).str.carrier s)
        (x.1.frame r) z = (x.1.vertex z).obj r,
    let D : ExplicitAffineAtlas P U := ⟨core, x.1.vertex, x.1.frame, eq⟩
    (∀ e s, D.matrixOverlap e s) ∧
    ∃ A : ∀ r : U.I₀, D.chartFixedArrays T r,
      (∀ r f, (A r f).matrices = (x.2 r).2.2 f) ∧
      (∀ f : P.FixedBlock, PolynomialFixedReductCompatible (P.equation (P.fixedVertex f))
        (P.rank (P.fixedVertex f)) (P.degree (P.fixedVertex f)).toSheaf
        (affineAtlasCover U) (D.vertex (P.fixedVertex f)) (originalFixedSource P T f)
        ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
        (fun r => (D.fixedIdentificationEquiv T r f).symm (A r f))) ∧
      (∀ z s, IsOriginalSharedSort P z s →
        PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf
          (affineAtlasCover U) (D.vertex z) s (Marked.freeModuleSheaf T.left (P.rank z s))
          (freeModuleSheaf_quasiCoherent T.left (P.rank z s))
          (D.toFramedNative.chartFreeMark (U := U) z s)) ∧
      (∀ p : P.Parameter, ParameterDatumCompatible (affineAtlasCover U)
        (polynomialCarrierDescentData (P.theory (P.parameterVertex p))
          (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf (affineAtlasCover U)
          (D.vertex (P.parameterVertex p)) (P.parameterSort p))
        (fun r => (D.core r).parameterOn (D.carrier r) (D.frame r) p))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
