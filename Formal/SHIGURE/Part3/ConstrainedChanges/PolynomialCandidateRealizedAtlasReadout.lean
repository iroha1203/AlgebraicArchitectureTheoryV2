import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRealizedChartReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAffineAtlasRelations

/-! # The affine atlas evaluates to actual framed native data

## Implementation notes

The vertex alignment in ExplicitAffineAtlas transports every mixed
change to the endpoints of the transition maps. Comparing the full
coordinate records across this transport lets us apply the chart
calculation before requiring compatibility on any overlap.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}

/-- Readout is unchanged by aligning the endpoint models of each generator. -/
private theorem rawData_congr {R : Type u} [CommRing R]
    {M N : ∀ v, SheafPolynomialModel (Spec (.of R)) (P.theory v) (P.rank v) (P.degree v).toSheaf}
    {H : ∀ e : P.shape.Edge, SheafPolynomialChange (P.interpretation e) (M e.1) (M e.2.1)}
    {K : ∀ e : P.shape.Edge, SheafPolynomialChange (P.interpretation e) (N e.1) (N e.2.1)}
    {F : ∀ v s, Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅ (M v).str.carrier s}
    {G : ∀ v s, Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅ (N v).str.carrier s}
    {p : ∀ a : P.Parameter, Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶
      (M (P.parameterVertex a)).str.carrier (P.parameterSort a)}
    {q : ∀ a : P.Parameter, Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶
      (N (P.parameterVertex a)).str.carrier (P.parameterSort a)}
    (models : M = N) (edges : ∀ e, HEq (H e) (K e)) (frames : HEq F G) (parameters : HEq p q) :
    PolynomialCandidateFullObject.rawData P M H F p = PolynomialCandidateFullObject.rawData P N K G q := by
  cases models
  cases eq_of_heq frames
  cases eq_of_heq parameters
  cases show H = K from funext fun e => eq_of_heq (edges e)
  rfl

variable {X : Scheme.{u}} {U : X.AffineOpenCover} (D : ExplicitAffineAtlas P U)

/-- Realize an arbitrary family of chart arrays using the given
vertex descent data. The local relations follow from the residuals. -/
def toFramedNative : FramedNativeAtlas P (affineAtlasCover U) where
  native := D.nativeDiagram
  frame := D.frame
  param r := (D.core r).parameterOn (D.carrier r) (D.frame r)
  relation := D.nativeRelations

/-- The original coefficients, rectangular matrices and retained columns
survive evaluation and re-extraction on the actual transition endpoints. -/
theorem toFramedNative_readout (r : U.I₀) :
    PolynomialCandidateFullObject.rawData P (D.toFramedNative.model r) (D.toFramedNative.edge r)
      (D.toFramedNative.frame r) (D.toFramedNative.param r) = (D.core r).data := by
  refine Eq.trans ?_ ((D.core r).realized_rawData (D.carrier r) (D.frame r))
  exact rawData_congr (funext (D.model_eq r)).symm (fun e => cast_heq _ _) HEq.rfl HEq.rfl

/-- Shared identities are read from the very arrays stored in the atlas. -/
theorem toFramedNative_shared (r : U.I₀) : D.toFramedNative.Shared r := by
  intro e
  rw [D.toFramedNative_readout r]
  exact (D.core r).shared e

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas
