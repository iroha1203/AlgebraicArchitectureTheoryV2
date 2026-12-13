import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramNormalForms
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramResidualChart
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisComparisonTransport

/-! # Arbitrary coefficient change of complete polynomial candidates

Every original coefficient, full generator matrix, parameter and inverse-unit
entry is transported by the given algebra homomorphism. All original residual
coefficients and path casts are preserved, using the completed polynomial,
linear and fixed-reduct transport APIs. No flatness assumption is imposed.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CompletionCandidates

open CategoryTheory MvPolynomial PolynomialRealizations

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] {P : PolynomialDiagramSpec k}

namespace PolynomialDiagramSpec.RawData

/-- The original independent coordinate action, including rectangular matrices. -/
def mapCoefficients (x : P.RawData R) (f : R →ₐ[k] S) : P.RawData S where
  coefficients v c := f (x.coefficients v c)
  matrices e := (x.matrices e).map f.toRingHom
  parameters p j := f (x.parameters p j)

/-- Bounded primitive extension commutes with every original coefficient map. -/
theorem mapCoefficients_vertex (x : P.RawData R) (f : R →ₐ[k] S) (v : P.shape.Vertex) :
    ((x.mapCoefficients f).vertex v) = (x.vertex v).baseChange f.toRingHom :=
  boundedPrimitivePolynomialEquiv_baseChange (P.degree v) f.toRingHom (x.coefficients v)

/-- All scalar readout coordinates retain their original entrywise action. -/
theorem mapCoefficients_coordinates (x : P.RawData R) (f : R →ₐ[k] S) :
    (x.mapCoefficients f).coordinates = fun i => f (x.coordinates i) := by
  funext i
  rcases i with ⟨v, c⟩ | (⟨e, s, i, j⟩ | ⟨p, i⟩) <;> rfl

/-- The original additional polynomial is evaluated with its same k-coefficients. -/
theorem mapCoefficients_aeval (x : P.RawData R) (f : R →ₐ[k] S)
    (p : MvPolynomial P.Coordinate k) :
    aeval (x.mapCoefficients f).coordinates p = f (aeval x.coordinates p) := by
  rw [x.mapCoefficients_coordinates f]
  exact (comp_aeval_apply x.coordinates f p).symm

end PolynomialDiagramSpec.RawData

/-- The original fixed data specializes along the composite coefficient map. -/
theorem diagramFixedData_baseChange (f : R →ₐ[k] S) (i : P.FixedBlock) :
    ((P.fixedData i).baseChange (algebraMap k R)).baseChange f.toRingHom =
      (P.fixedData i).baseChange (algebraMap k S) := by
  rw [NaturalStructure.baseChange_comp]
  congr 1
  exact RingHom.ext (fun a => f.commutes a)

namespace CandidateDiagram

/-- Transport all original candidate coordinates and unit inverses, deriving
all defining equations from the actual polynomial transport theorems. -/
def mapCoefficients (c : CandidateDiagram P R) (f : R →ₐ[k] S) : CandidateDiagram P S where
  data := c.data.mapCoefficients f
  laws v l j ν := by
    rw [c.data.mapCoefficients_vertex f v,
      ActualPolynomialEquation.residual_coeff_baseChange, c.laws, map_zero]
  total e op j ν := by
    rw [c.data.mapCoefficients_vertex f e.1, c.data.mapCoefficients_vertex f e.2.1]
    change coeff ν (totalStructureLinearResidual (P.interpretation e)
      ((c.data.vertex e.1).baseChange f.toRingHom)
      ((c.data.vertex e.2.1).baseChange f.toRingHom)
      ((c.data.matrices e).map f.toRingHom) op j) = 0
    rw [totalStructureLinearResidual_coeff_baseChange (P.interpretation e), c.total, map_zero]
  quantity e q j ν := by
    rw [c.data.mapCoefficients_vertex f e.1, c.data.mapCoefficients_vertex f e.2.1]
    change coeff ν (quantityStructureLinearResidual (P.interpretation e)
      ((c.data.vertex e.1).baseChange f.toRingHom)
      ((c.data.vertex e.2.1).baseChange f.toRingHom)
      ((c.data.matrices e).map f.toRingHom) q j) = 0
    rw [quantityStructureLinearResidual_coeff_baseChange (P.interpretation e), c.quantity, map_zero]
  shared e := fixedMatrices_map (P.sharedSorts e) (P.sharedRanks e)
    (c.data.matrices e) f.toRingHom (c.shared e)
  relations r s i j := by
    have h := congrArg f (c.relations r s i j)
    change diagramPathMatrix P (fun e => (c.data.matrices e).map f.toRingHom)
      (P.shape.left r) s i j =
      diagramPathMatrix P (fun e => (c.data.matrices e).map f.toRingHom)
        (P.shape.right r) s
          (Fin.cast (congrArg (P.rank (P.shape.target r))
            (congrFun (P.relationTyping r).onSort_eq s)) i) j
    rw [← diagramPathMatrix_map, ← diagramPathMatrix_map]
    exact h
  fixed i := by
    rw [c.data.mapCoefficients_vertex f,
      ← diagramFixedData_baseChange (P := P) f i]
    constructor
    · intro op j ν
      rw [fixedTotalResidual_baseChange, coeff_map, (c.fixed i).1, map_zero]
    · intro q j ν
      rw [fixedQuantityResidual_baseChange, coeff_map, (c.fixed i).2, map_zero]
  equations i := by rw [c.data.mapCoefficients_aeval f, c.equations, map_zero]
  unitInverse i := f (c.unitInverse i)
  unitEquation i := by
    rw [c.data.mapCoefficients_aeval f, ← map_mul, c.unitEquation, map_one]

/-- Coefficient evaluation recovers the original independently restricted
vertex model, rather than a separately chosen generated model. -/
theorem mapCoefficients_model (c : CandidateDiagram P R) (f : R →ₐ[k] S)
    (v : P.shape.Vertex) :
    (c.mapCoefficients f).model v = (c.model v).baseChange f.toRingHom :=
  Subtype.ext (c.data.mapCoefficients_vertex f v)

/-- Every original independent state map is transported by restricting to
the new coefficient algebras. -/
theorem mapCoefficients_edge (c : CandidateDiagram P R) (f : R →ₐ[k] S)
    (e : P.shape.Edge) :
    ((c.mapCoefficients f).change e).val = (c.change e).val.semanticBaseChange f.toRingHom := by
  apply NaturalLinearStateFamily.matrices_injective
  rw [NaturalLinearStateFamily.matrices_semanticBaseChange]
  change ((c.data.matrices e).map f.toRingHom).toNatural.matrices =
    (c.data.matrices e).toNatural.matrices.map f.toRingHom
  rw [StateMatrices.matrices_toNatural, StateMatrices.matrices_toNatural]

/-- Identity coefficient change preserves the entire original candidate. -/
theorem mapCoefficients_id (c : CandidateDiagram P R) :
    c.mapCoefficients (AlgHom.id k R) = c := by
  apply eq_of_data_inverse_eq (P := P) (R := R)
    (c := c.mapCoefficients (AlgHom.id k R)) (d := c)
  · apply PolynomialDiagramSpec.RawData.ext <;> rfl
  · rfl

/-- Successive arbitrary coefficient changes preserve every coordinate and
therefore give the same complete original candidate as their composite. -/
theorem mapCoefficients_comp {U : Type u} [CommRing U] [Algebra k U]
    (c : CandidateDiagram P R) (f : R →ₐ[k] S) (g : S →ₐ[k] U) :
    (c.mapCoefficients f).mapCoefficients g = c.mapCoefficients (g.comp f) := by
  apply eq_of_data_inverse_eq
  · apply PolynomialDiagramSpec.RawData.ext <;> rfl
  · rfl

end CandidateDiagram

end SHIGURE.SemanticChanges.CompletionCandidates
