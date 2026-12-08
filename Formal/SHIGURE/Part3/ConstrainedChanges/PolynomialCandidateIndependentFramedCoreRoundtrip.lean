import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartFramedRealization
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentPathMatrices
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentPrimitiveResiduals

/-! # The original independent affine models and mixed generators round trip -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (r : A.affineCover.I₀)

/-- The independent actual original affine chart supplies all Law,
primitive, shared and named path residuals on its own raw arrays. -/
noncomputable def affineChartCore : ExplicitChartCore P (A.affineCover.X r) where
  data := A.affineRawData r
  law := A.affineRawData_laws r
  total e := (A.affineRawData_mixed r e).1
  quantity e := (A.affineRawData_mixed r e).2
  shared := A.affineRawMatrices_shared r
  relation := A.affineRawData_path_relations r law

/-- The frames are the frames of the actual original local carriers. -/
noncomputable abbrev affineChartCarriers (v : P.shape.Vertex) (s : (P.signature v).SortType) :=
  (A.affinePulledModel (A.affineChart r) v).str.carrier s

/-- Reconstructing the natural diagrams from their lawful arrays returns
the entire originally extracted natural diagram. -/
theorem affineChartCore_naturalData :
    (A.affineChartCore law r).naturalData = A.affineNaturalData r :=
  NaturalDiagramData.eq_of_readout_eq
    (((A.affineChartCore law r).naturalData_readout).trans (A.affineNaturalData_readout r).symm)

/-- This reconstruction of an independent affine chart returns its actual
original locally free sheaf models, including the full primitive operations. -/
theorem affineChartCore_model (v : P.shape.Vertex) :
    (A.affineChartCore law r).modelOn (A.affineChartCarriers r) (A.affineFrame r) v =
      A.affinePulledModel (A.affineChart r) v := by
  let restore (D : NaturalDiagramData P (A.affineCover.X r)) :=
    NaturalModel.toSpecSheafOnCarriers (R := A.affineCover.X r) (sig := P.signature v)
      (P.rank v) (P.equation v) (D.models v) (P.degree v) (D.bounds v)
      (A.affineChartCarriers r v) (A.affineFrame r v)
  exact (congrArg restore (A.affineChartCore_naturalData law r)).trans (A.affineModel_recovers r v)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
