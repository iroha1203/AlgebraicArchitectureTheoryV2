import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDescendedAffineTest
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedRecovery

/-! # Model and generator readouts in the actual affine counit frames -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)
  {Y : Scheme.{u}} (r : cover.I₀) (f : Y ⟶ cover.X r)

local notation "fᵣ" => cover.f r
local notation "chart" => Scheme.toSpecΓ (cover.X r)
local notation "native" => D.chartNativeData r

variable [IsAffine Y]

/-- Primitive-coefficient extraction really reads the C2 descended model
in the frame of the chosen test, and recovers the original affine pullback. -/
theorem affineTestModel_recovers (v : P.shape.Vertex) :
    SheafPolynomialModel.toChartNaturalModel (X := Y) (T := P.theory v) (rank := P.rank v) (P.degree v)
      (D.affineTestDescendedModel r f v) (D.affineTestFrame r f v) =
    SheafPolynomialModel.toChartNaturalModel (X := Y) (T := P.theory v) (rank := P.rank v) (P.degree v)
      (D.affineTestOriginalModel r f v) (D.affineTestOriginalFrame r f v) := by
  refine SheafPolynomialModel.toChartNaturalModel_eq_of_framed_hom
    (X := Y) (S := P.theory v) (m := P.rank v)
    (A := D.affineTestDescendedModel r f v) (A' := D.affineTestOriginalModel r f v)
    (P.degree v) (D.affineTestCounit r f v).hom
    (D.affineTestFrame r f v) (D.affineTestOriginalFrame r f v) ?_
  intro s
  exact D.affineTestFrame_counit r f v s

/-- All original generator matrices are extracted from the actual descended
arrow in the same recovering frames as its two incident vertices. -/
theorem affineTestChange_recovers (h : P.shape.Edge) :
    (freeChartChangeEquiv (X := Y) (S := P.theory h.1) (T := P.theory h.2.1)
      (m := P.rank h.1) (n := P.rank h.2.1) (P.degree h.1) (P.degree h.2.1)
      (D.affineTestDescendedModel r f h.1) (D.affineTestDescendedModel r f h.2.1)
      (D.affineTestFrame r f h.1) (D.affineTestFrame r f h.2.1)
      (P.interpretation h) (D.affineTestDescendedChange r f h)).val =
    (freeChartChangeEquiv (X := Y) (S := P.theory h.1) (T := P.theory h.2.1)
      (m := P.rank h.1) (n := P.rank h.2.1) (P.degree h.1) (P.degree h.2.1)
      (D.affineTestOriginalModel r f h.1) (D.affineTestOriginalModel r f h.2.1)
      (D.affineTestOriginalFrame r f h.1) (D.affineTestOriginalFrame r f h.2.1)
      (P.interpretation h) (D.affineTestOriginalChange r f h)).val :=
  freeChartChangeEquiv_eq_of_framed_square (X := Y) (S := P.theory h.1) (T := P.theory h.2.1)
    (m := P.rank h.1) (n := P.rank h.2.1) (P.degree h.1) (P.degree h.2.1) (P.interpretation h)
    (D.affineTestCounit r f h.1).hom (D.affineTestCounit r f h.2.1).hom
    (D.affineTestDescendedChange r f h) (D.affineTestOriginalChange r f h)
    (D.affineTestFrame r f h.1) (D.affineTestOriginalFrame r f h.1)
    (D.affineTestFrame r f h.2.1) (D.affineTestOriginalFrame r f h.2.1)
    (D.affineTestFrame_counit r f h.1) (D.affineTestFrame_counit r f h.2.1)
    (D.affineTestGenerator_counit r f h)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
