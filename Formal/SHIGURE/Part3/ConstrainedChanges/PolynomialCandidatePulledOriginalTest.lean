import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraEffective
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedTestReadoutTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualTestComposition

/-! # Reading an original test along a composite in Theorem 8.6

## Implementation notes

Use a single original test over the composite. The module composition
isomorphism carries each pulled frame to the original diagram. This puts
both legs of a refinement in the domain of Definition 8.5's existing
comparison hypothesis, avoiding a second invariance predicate for spans.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    {q : Spec (.of R) ⟶ T.left} (t : A.OriginalAffineTest q) (f : Spec (.of S) ⟶ Spec (.of R))

/-- The original test on the composite retains the prescribed shared frames. -/
def pulledOriginalTest : A.OriginalAffineTest (f ≫ q) where
  frame v s := pullFreeFrame f (t.frame v s) ≪≫
    moduleCompositionIso q f (f ≫ q) rfl ((A.model v).str.carrier s)
  shared v s h := by
    rw [t.shared v s h]
    exact pullFreeFrame_composition q f rfl (A.sharedFrame v s h)

/-- The comparison of Proposition 7.9 on the original vertex after two restrictions. -/
private abbrev comparison (v : P.shape.Vertex) := testCompositionIso q f rfl (A.model v)

/-- Transport the chosen basis along the canonical comparison. -/
private theorem frame_square (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    (((A.framedExtraTest t).pullback f).frame v s).hom ≫ (comparison A (q := q) f v).hom.onSort s =
      ((A.pulledOriginalTest t f).frame v s).hom := by
  rw [testCompositionIso_hom_onSort]
  rfl

/-- Rectangular changes remain the actual changes of the original diagram. -/
private theorem edge_square (e : P.shape.Edge) (s : (P.signature e.1).SortType) :
    (((A.framedExtraTest t).pullback f).edge e).onSort s ≫
        (comparison A (q := q) f e.2.1).hom.onSort ((P.interpretation e).onSort s) =
      (comparison A (q := q) f e.1).hom.onSort s ≫
        ((A.framedExtraTest (A.pulledOriginalTest t f)).edge e).onSort s := by
  rw [testCompositionIso_hom_onSort, testCompositionIso_hom_onSort]
  exact testComposition_naturality q f rfl ((A.edge e).onSort s)

/-- Compatibility uses the free source line for each retained section. -/
private theorem parameter_square (p : P.Parameter) :
    ((A.framedExtraTest t).pullback f).parameter p ≫
      (comparison A (q := q) f (P.parameterVertex p)).hom.onSort (P.parameterSort p) =
      (A.framedExtraTest (A.pulledOriginalTest t f)).parameter p := by
  rw [testCompositionIso_hom_onSort]
  exact testComposition_parameter q f rfl (A.parameter p)

/-- The two readings agree simultaneously on every entry of Definition 8.5. -/
theorem pulledOriginalTest_readout :
    ((A.framedExtraTest t).pullback f).readout =
      (A.framedExtraTest (A.pulledOriginalTest t f)).readout :=
  ((A.framedExtraTest t).pullback f).readout_eq_of_framed_iso
    (A.framedExtraTest (A.pulledOriginalTest t f)) (comparison A (q := q) f)
    (frame_square A t f) (edge_square A t f) (parameter_square A t f)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
