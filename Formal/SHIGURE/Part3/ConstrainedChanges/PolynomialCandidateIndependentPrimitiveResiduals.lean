import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentSharedChartMatrix

/-! # Original Law and mixed primitive residuals on the independent affine chart -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory MvPolynomial PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

/-- Use the natural model's Law to obtain vanishing of every vertex residual coefficient in the
affine extraction of Theorem 8.6. -/
private theorem naturalVertex_residual {k R : Type u} [CommRing k] [CommRing R]
    {P : PolynomialDiagramSpec k} (D : NaturalDiagramData P R) (v : P.shape.Vertex)
    (l : P.LawName v) (j) (ν) :
    coeff ν ((P.equation v l).residual (D.readout.vertex v) j) = 0 := by
  have vertex : D.readout.vertex v = (D.models v).val := D.readout_recovers_vertex v
  rw [vertex]
  exact (equationTheory_holds_all_iff_coeff_zero (P.equation v) (D.models v).val).1
    (D.models v).property l j ν

/-- Apply preservation by the given natural generator to obtain both operation and quantity
residuals of Definition 8.5. -/
private theorem naturalGenerator_residuals {k R : Type u} [CommRing k] [CommRing R]
    {P : PolynomialDiagramSpec k} (D : NaturalDiagramData P R) (e : P.shape.Edge) :
    (∀ f j ν, coeff ν (totalStructureLinearResidual (P.interpretation e)
      (D.readout.vertex e.1) (D.readout.vertex e.2.1) (D.readout.matrices e) f j) = 0) ∧
    (∀ f j ν, coeff ν (quantityStructureLinearResidual (P.interpretation e)
      (D.readout.vertex e.1) (D.readout.vertex e.2.1) (D.readout.matrices e) f j) = 0) := by
  have vertex (v : P.shape.Vertex) : D.readout.vertex v = (D.models v).val :=
    D.readout_recovers_vertex v
  rw [vertex e.1, vertex e.2.1]
  change (∀ f j ν, coeff ν (totalStructureLinearResidual (P.interpretation e)
      (D.models e.1).val (D.models e.2.1).val (D.edge e).val.matrices f j) = 0) ∧
    (∀ f j ν, coeff ν (quantityStructureLinearResidual (P.interpretation e)
      (D.models e.1).val (D.models e.2.1).val (D.edge e).val.matrices f j) = 0)
  apply (linearPreservesAll_iff_coeff_zero (P.interpretation e)
    (D.models e.1) (D.models e.2.1) (D.edge e).val.matrices).1
  rw [NaturalLinearStateFamily.toNatural_matrices]
  exact (D.edge e).property

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (r : A.affineCover.I₀)

/-- The actual lawful natural operations and mixed maps on the affine
chart use the shared identities derived from their original marks. -/
noncomputable def affineNaturalData : NaturalDiagramData P (A.affineCover.X r) :=
  PolynomialCandidateFullObject.naturalData P (A.affinePulledModel (A.affineChart r)) (A.affinePulledEdge (A.affineChart r))
    (A.affineFrame r) (A.affineParameter (A.affineChart r)) (A.affineRawMatrices_shared r)

/-- The independently recovered natural diagram has exactly the original
coefficient readout used by the other chart constructions. -/
theorem affineNaturalData_readout : (A.affineNaturalData r).readout = A.affineRawData r :=
  PolynomialCandidateFullObject.naturalData_readout P (A.affinePulledModel (A.affineChart r)) (A.affinePulledEdge (A.affineChart r))
    (A.affineFrame r) (A.affineParameter (A.affineChart r)) (A.affineRawMatrices_shared r)

/-- The chosen affine chart has the original primitive Law residuals. -/
theorem affineRawData_laws (v : P.shape.Vertex) (l : P.LawName v) (j) (ν) :
    coeff ν ((P.equation v l).residual ((A.affineRawData r).vertex v) j) = 0 := by
  rw [← A.affineNaturalData_readout r]
  exact naturalVertex_residual (A.affineNaturalData r) v l j ν

/-- An actual original mixed generator yields both kinds of primitive
residual equations from its all-algebra preservation. -/
theorem affineRawData_mixed (e : P.shape.Edge) :
    (∀ f j ν, coeff ν (totalStructureLinearResidual (P.interpretation e)
      ((A.affineRawData r).vertex e.1) ((A.affineRawData r).vertex e.2.1)
      ((A.affineRawData r).matrices e) f j) = 0) ∧
    (∀ f j ν, coeff ν (quantityStructureLinearResidual (P.interpretation e)
      ((A.affineRawData r).vertex e.1) ((A.affineRawData r).vertex e.2.1)
      ((A.affineRawData r).matrices e) f j) = 0) := by
  rw [← A.affineNaturalData_readout r]
  exact naturalGenerator_residuals (A.affineNaturalData r) e

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
