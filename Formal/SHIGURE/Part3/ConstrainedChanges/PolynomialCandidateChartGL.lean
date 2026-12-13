import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramRuleTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisAction

/-! # Reading the extra polynomial conditions after an original GL comparison

Definition 8.5 expresses the extra conditions on raw coordinates. Transport
acts on the primitive, edge, and parameter data simultaneously. Thus the
unit equation specifies an inverse of the newly read value in Theorem 8.6.
Implementation notes: the action uses the forward comparison matrices and
the existing conjugation API (which takes the inverse basis convention).
It acts on raw data so that the extra conditions can be checked after
transport, including for polynomials whose values vary with the frame.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData

open PolynomialRealizations

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} (x : P.RawData R)

/-- Read all original coordinates in the destination frame of the forward
GL comparison of Definition 8.5. -/
def changeChart (G : P.ComparisonMatrices R) : P.RawData R where
  coefficients v := (boundedPrimitivePolynomialEquiv (P.degree v)).symm
    ⟨(x.vertex v).changeBasis (G v)⁻¹,
      (x.vertex v).changeBasis_hasDegreeBounds (G v)⁻¹ (P.degree v) (x.vertex_bounds v)⟩
  matrices e := ((x.edge e).changeBasis (G e.1)⁻¹ (G e.2.1)⁻¹).matrices
  parameters p := (G (P.parameterVertex p)).natural.app R (P.parameterSort p) (x.parameters p)

/-- The GL coordinate change retains the actual conjugate primitive structure. -/
theorem changeChart_vertex (G : P.ComparisonMatrices R) (v : P.shape.Vertex) :
    (x.changeChart G).vertex v = (x.vertex v).changeBasis (G v)⁻¹ :=
  congrArg Subtype.val ((boundedPrimitivePolynomialEquiv (P.degree v)).apply_symm_apply _)

/-- The GL coordinate change conjugates the entire rectangular edge family. -/
theorem changeChart_edge (G : P.ComparisonMatrices R) (e : P.shape.Edge) :
    (x.changeChart G).edge e = (x.edge e).changeBasis (G e.1)⁻¹ (G e.2.1)⁻¹ :=
  NaturalLinearStateFamily.toNatural_matrices _

/-- Full original primitive and state readouts determine the raw diagram. -/
private theorem eq_of_readout {x y : P.RawData R}
    (hv : ∀ v, x.vertex v = y.vertex v) (he : ∀ e, x.edge e = y.edge e)
    (hp : x.parameters = y.parameters) : x = y := by
  apply PolynomialDiagramSpec.RawData.ext
  · funext v
    apply (boundedPrimitivePolynomialEquiv (P.degree v)).injective
    exact Subtype.ext (hv v)
  · funext e
    have h := congrArg NaturalLinearStateFamily.matrices (he e)
    simpa only [StateMatrices.matrices_toNatural] using h
  · exact hp

/-- Action lemma for Definition 8.5. Identity basis changes preserve each part of the chart readout,
allowing extra polynomial conditions to be checked in the initial coordinates. -/
theorem changeChart_one : x.changeChart 1 = x := by
  apply eq_of_readout
  · intro v
    rw [changeChart_vertex]
    change (x.vertex v).changeBasis (1 : PolynomialBasisFamily R (P.rank v))⁻¹ = _
    rw [inv_one, NaturalStructure.changeBasis_one]
  · intro e
    rw [changeChart_edge]
    change (x.edge e).changeBasis (1 : PolynomialBasisFamily R (P.rank e.1))⁻¹
      (1 : PolynomialBasisFamily R (P.rank e.2.1))⁻¹ = _
    rw [inv_one, inv_one, NaturalLinearStateFamily.changeBasis_one]
  · funext p j
    change ((1 : PolynomialBasisFamily R (P.rank (P.parameterVertex p))).natural.app R
      (P.parameterSort p) (x.parameters p)) j = _
    rw [PolynomialBasisFamily.natural_one]
    rfl

/-- Successive comparisons read the destination coordinates in the original
forward product order, including for noncommuting GL matrices. -/
theorem changeChart_comp (G H : P.ComparisonMatrices R) :
    (x.changeChart G).changeChart H = x.changeChart (H * G) := by
  apply eq_of_readout
  · intro v
    simp only [changeChart_vertex, NaturalStructure.changeBasis_mul, Pi.mul_apply, mul_inv_rev]
  · intro e
    simp only [changeChart_edge, NaturalLinearStateFamily.changeBasis_mul, Pi.mul_apply, mul_inv_rev]
  · funext p j
    change ((H (P.parameterVertex p)).natural.app R (P.parameterSort p)
      ((G (P.parameterVertex p)).natural.app R (P.parameterSort p) (x.parameters p))) j =
      (((H * G) (P.parameterVertex p)).natural.app R (P.parameterSort p) (x.parameters p)) j
    rw [Pi.mul_apply, PolynomialBasisFamily.natural_mul]
    rfl

end SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData

namespace SHIGURE.ConstrainedChanges.WholeDiagramMatrixComparison

open PolynomialRealizations SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k} {c d : CandidateDiagram P R}
  (a : WholeDiagramMatrixComparison c.toSemantic d.toSemantic)

/-- The original whole comparison equations identify every computed
destination coordinate with the independent destination candidate. -/
theorem changeChart_eq : c.data.changeChart a.matrices = d.data := by
  apply PolynomialDiagramSpec.RawData.eq_of_readout
  · intro v
    rw [PolynomialDiagramSpec.RawData.changeChart_vertex]
    have h : d.data.vertex v =
        (c.data.vertex v).changeBasis (a.matrices v).toNaturalIso.symm.toBasisFamily :=
      (a.toNative.vertexIso v).target_eq_changeBasis
    rw [NaturalLinearStateIso.symm_toBasisFamily,
      PolynomialBasisFamily.toNaturalIso_toBasisFamily] at h
    exact h.symm
  · intro e
    rw [PolynomialDiagramSpec.RawData.changeChart_edge]
    apply NaturalLinearStateFamily.ext
    intro S inst alg s x
    rw [NaturalLinearStateFamily.changeBasis_app, inv_inv]
    have h := a.square e S s (((a.matrices e.1)⁻¹).natural.app S s x)
    rw [PolynomialBasisFamily.apply_inverse] at h
    exact h.symm
  · funext p
    have h := a.parameter p R
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using h

/-- The original extra equation vanishes on the actual GL-transported
coordinate array. -/
theorem changeChart_extra_eq_zero (i : P.EquationName) :
    MvPolynomial.aeval (c.data.changeChart a.matrices).coordinates (P.extraEquation i) = 0 :=
  (congrArg (fun x : P.RawData R => MvPolynomial.aeval x.coordinates (P.extraEquation i))
    a.changeChart_eq).trans (d.equations i)

/-- The destination inverse satisfies the unit equation for the newly
computed coordinate array, as required in Theorem 8.6. -/
theorem changeChart_unitEquation (i : P.UnitName) :
    d.unitInverse i *
      MvPolynomial.aeval (c.data.changeChart a.matrices).coordinates (P.unitValue i) = 1 :=
  (congrArg (fun x : P.RawData R => d.unitInverse i *
    MvPolynomial.aeval x.coordinates (P.unitValue i)) a.changeChart_eq).trans (d.unitEquation i)

end SHIGURE.ConstrainedChanges.WholeDiagramMatrixComparison
