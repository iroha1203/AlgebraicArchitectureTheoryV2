import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentChartReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalExtraEvaluation

/-! # The extra conditions on actual affine tests of the independent diagram -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)

/-- An affine test of the independent diagram uses the actual original
shared frames. Its ordinary local frames may be chosen independently. -/
structure OriginalAffineTest {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ T.left) where
  frame (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    Marked.freeModuleSheaf (Spec (.of R)) (P.rank z s) ≅ ((A.model z).pullback q).str.carrier s
  shared (z : P.shape.Vertex) (s : (P.signature z).SortType) (h : IsOriginalSharedSort P z s) :
    frame z s = pullFreeFrame q (A.sharedFrame z s h)

/-- The scalar map of an affine test comes from its actual composite to the
original Spec k. -/
noncomputable def extraTestScalarMap {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ T.left) :
    k →+* R :=
  (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom.comp
    (((q ≫ T.hom).appTop.hom).comp (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.toRingHom)

variable {R : Type u} [CommRing R] {q : Spec (.of R) ⟶ T.left}

/-- The independent original natural operations, mixed state maps and
parameters are evaluated on the test's general element and standard basis.
This owns no Law, fixed-mark or additional-locus certificate. -/
noncomputable def OriginalAffineTest.readout (test : A.OriginalAffineTest q) : P.RawData R :=
  PolynomialCandidateFullObject.rawData P (fun z => (A.model z).pullback q)
    (fun e => (A.edge e).pullback q) test.frame (fun p =>
      (freeModuleSheafPullbackIso q 1).inv ≫ (Scheme.Modules.pullback q).map (A.parameter p))

/-- The original extra tests are evaluated over the scalar map of this
actual affine test. -/
def OriginalAffineTest.ExtraConditions (test : A.OriginalAffineTest q) : Prop :=
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  (OriginalAffineTest.readout A test).OriginalExtraConditions

/-- The common affine cover is itself a family of tests of the independent
global diagram, including its original shared marks. -/
noncomputable def affineOriginalTest (r : A.affineCover.I₀) :
    A.OriginalAffineTest (A.affineCover.f r) where
  frame := A.affineFrame r
  shared := A.affineFrame_shared r

/-- Evaluating on an original chart's test reads the same exact data as
the main independent reverse chart. -/
theorem affineOriginalTest_readout (r : A.affineCover.I₀) :
    OriginalAffineTest.readout A (A.affineOriginalTest r) = A.affineRawData r := rfl

/-- Intrinsic extra conditions for a diagram test its ordinary affine
models directly. No previously legal coordinate candidate is an input. -/
def IntrinsicOriginalExtras : Prop :=
  ∀ (R : Type u) [CommRing R] (q : Spec (.of R) ⟶ T.left) (test : A.OriginalAffineTest q),
    OriginalAffineTest.ExtraConditions A test

/-- The named chart's extra inverse record is derived from the independent
natural evaluation on the very same chart. -/
noncomputable def affineExtraWitness (h : A.IntrinsicOriginalExtras) (r : A.affineCover.I₀) :
    letI : Algebra k (A.affineCover.X r) := (extraTestScalarMap (T := T) (A.affineCover.f r)).toAlgebra
    (A.affineRawData r).OriginalExtraWitness := by
  letI : Algebra k (A.affineCover.X r) := (extraTestScalarMap (T := T) (A.affineCover.f r)).toAlgebra
  exact PolynomialDiagramSpec.RawData.OriginalExtraConditions.toWitness
    (h (A.affineCover.X r) (A.affineCover.f r) (A.affineOriginalTest r))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
