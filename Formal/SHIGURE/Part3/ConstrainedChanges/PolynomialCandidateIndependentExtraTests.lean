import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentChartReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAffineTestScalars

/-!
# Original marked affine tests with prescribed coordinates

The charts contain frames of the independently given diagram. The named fixed
identifications and retained sections are pulled from that same diagram.
A coordinate in a fixed declaration is read against its specified value.

## Implementation notes

Definition 8.5 reads extra polynomials on the semantic diagram. We index
the frames of an existing FramedAffineChart by its map so that two tests
over that map have the same scalar ring and pulled carriers without casts.
The shared frame equality is the chart's existing typing constraint.
The prescribed values and extra conditions are separate predicates.
Bundling a solution of the candidate equations into a test would make
the reverse implication in Theorem 8.6 circular.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))}

/-- The labels and scalar values that are part of the fixed data when
the original extra locus depends on prescribed coordinates. -/
structure OriginalExtraCoordinates (P : PolynomialDiagramSpec k) (T : Over (Spec (.of k))) where
  /-- Coordinates of the fixed declaration in Definition 8.5. -/
  labels : Set P.Coordinate
  /-- Global sections to be pulled to each affine chart. -/
  value : labels → Γ(T.left, ⊤)

/-- Two prescriptions coincide when they fix the same labels and sections. -/
@[ext] theorem OriginalExtraCoordinates.ext {a b : OriginalExtraCoordinates P T}
    (labels : a.labels = b.labels) (value : HEq a.value b.value) : a = b := by
  cases a
  cases b
  cases labels
  cases eq_of_heq value
  rfl

variable (A : IndependentMarkedDiagram P T)
    {R : Type u} [CommRing R] {q : Spec (.of R) ⟶ T.left}

/-- The original diagram in a frame on a specified affine scheme. At
shared sorts the frame is pulled from the original shared mark. -/
structure OriginalAffineTest (q : Spec (.of R) ⟶ T.left) where
  /-- Trivializations of the actual pulled carriers. -/
  frame (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    Marked.freeModuleSheaf (Spec (.of R)) (P.rank z s) ≅ ((A.model z).pullback q).str.carrier s
  /-- Compatibility with the frame of the named common reduct. -/
  shared (z : P.shape.Vertex) (s : (P.signature z).SortType) (h : IsOriginalSharedSort P z s) :
    frame z s = pullFreeFrame q (A.sharedFrame z s h)

/-- Once the map is fixed, the frames determine the entire chart. -/
@[ext] theorem OriginalAffineTest.ext {A : IndependentMarkedDiagram P T}
    {a b : A.OriginalAffineTest q} (h : a.frame = b.frame) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- The full chart is of the same independently specified original diagram,
so its fixed identifications and retained sections are the original pullbacks. -/
def OriginalAffineTest.toFramedAffineChart (test : A.OriginalAffineTest q) : A.FramedAffineChart where
  ring := .of R
  map := q
  frame := test.frame
  frame_shared := test.shared

/-- Extract the scalar entries of the actual original models, generators
and retained sections in the test's specified frames. -/
def OriginalAffineTest.readout (test : A.OriginalAffineTest q) : P.RawData R :=
  let chart := OriginalAffineTest.toFramedAffineChart A test
  PolynomialCandidateFullObject.rawData P (A.affinePulledModel chart) (A.affinePulledEdge chart)
    chart.frame (A.affineParameter chart)

/-- A presentation is allowed when its declared fixed coordinate entries
are the restrictions of the supplied scalar values. -/
def OriginalAffineTest.Allowed (test : A.OriginalAffineTest q)
    (fixed : OriginalExtraCoordinates P T) : Prop :=
  ∀ i (h : i ∈ fixed.labels), (OriginalAffineTest.readout A test).coordinates i =
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv (q.appTop.hom (fixed.value ⟨i, h⟩))

/-- Read the original equations and unit conditions in one explicitly
specified presentation of the independent diagram. -/
def OriginalAffineTest.ExtraConditions (test : A.OriginalAffineTest q) : Prop :=
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  (OriginalAffineTest.readout A test).OriginalExtraConditions

/-- An allowed original affine test has the extra locus precisely when
its actual original scalar readout satisfies the equations and unit tests. -/
def HasOriginalExtrasOn (fixed : OriginalExtraCoordinates P T) (test : A.OriginalAffineTest q) : Prop :=
  OriginalAffineTest.Allowed A test fixed ∧ OriginalAffineTest.ExtraConditions A test

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
