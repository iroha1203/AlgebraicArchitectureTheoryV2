import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalPointModels

/-! # Lawful affine coordinates before fixed identifications and extra tests -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory MvPolynomial PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}

/-- The original Law, mixed preservation, shared and path residuals on
the actual scalar arrays. A fixed block will have its own full GL and
its own primitive preservation condition. -/
structure ExplicitChartCore (P : PolynomialDiagramSpec k) (R : Type u) [CommRing R] where
  data : P.RawData R
  law (v : P.shape.Vertex) (l : P.LawName v) (j) (ν) :
    coeff ν ((P.equation v l).residual (data.vertex v) j) = 0
  total (e : P.shape.Edge) (f) (j) (ν) :
    coeff ν (totalStructureLinearResidual (P.interpretation e)
      (data.vertex e.1) (data.vertex e.2.1) (data.matrices e) f j) = 0
  quantity (e : P.shape.Edge) (f) (j) (ν) :
    coeff ν (quantityStructureLinearResidual (P.interpretation e)
      (data.vertex e.1) (data.vertex e.2.1) (data.matrices e) f j) = 0
  shared (e : P.shape.Edge) :
    fixedMatrices (P.sharedSorts e) (P.sharedRanks e) (data.matrices e)
  relation (r : P.shape.RelationName) (s) (i) (j) :
    diagramPathMatrix P data.matrices (P.shape.left r) s i j =
      diagramPathMatrix P data.matrices (P.shape.right r) s
        (Fin.cast (congrArg (P.rank (P.shape.target r)) (congrFun (P.relationTyping r).onSort_eq s)) i) j

namespace ExplicitChartCore

variable (C : ExplicitChartCore P R)

/-- The same residuals give the original bounded lawful natural vertices. -/
def model (v : P.shape.Vertex) : NaturalModel R (P.theory v) (P.rank v) :=
  naturalModelOfResidualCoefficients (P.equation v) (C.data.vertex v) (C.law v)

/-- The all-algebra primitive preservation follows from both groups of
residual coefficients, for each original rectangular generator matrix. -/
def edge (e : P.shape.Edge) :
    NaturalLinearPrimitiveChange (P.interpretation e) (C.model e.1) (C.model e.2.1) :=
  ⟨C.data.edge e,
    (structureLinearPreservesAll_models_iff (P.interpretation e) (C.model e.1)
      (C.model e.2.1) (C.data.edge e)).1
        ((structureLinearPreservesAll_iff_coeff_zero (P.interpretation e)
          (C.data.vertex e.1) (C.data.vertex e.2.1) (C.data.matrices e)).2
            ⟨C.total e, C.quantity e⟩)⟩

/-- Reconstruct the original natural families in every original degree,
with the shared states and all retained parameters unchanged. -/
def naturalData : NaturalDiagramData P R where
  models := C.model
  bounds v := C.data.vertex_bounds v
  edge := C.edge
  shared e := (fixedMatrices_iff_fixesSharedSorts
    (P.sharedSorts e) (P.sharedRanks e) (C.data.matrices e)).1 (C.shared e)
  parameters := C.data.parameters

/-- Re-extraction recovers the entire original coordinate data. -/
theorem naturalData_readout : C.naturalData.readout = C.data := by
  apply PolynomialDiagramSpec.RawData.ext
  · funext v
    change (boundedPrimitivePolynomialEquiv (P.degree v)).symm
      (boundedPrimitivePolynomialEquiv (P.degree v) (C.data.coefficients v)) = C.data.coefficients v
    exact (boundedPrimitivePolynomialEquiv (P.degree v)).left_inv _
  · funext e
    exact StateMatrices.matrices_toNatural (C.data.matrices e)
  · rfl

/-- The original chart reconstructs actual locally free bounded vertices
on the affine test, in the standard frame of its coefficient arrays. -/
abbrev localModel (v : P.shape.Vertex) :=
  PolynomialCandidatePointLocal.Realization.model C.naturalData v

/-- The full original generator reconstructs to an actual mixed sheaf
map on those same local models. -/
abbrev localEdge (e : P.shape.Edge) :=
  PolynomialCandidatePointLocal.Realization.edge C.naturalData e

end ExplicitChartCore
end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
