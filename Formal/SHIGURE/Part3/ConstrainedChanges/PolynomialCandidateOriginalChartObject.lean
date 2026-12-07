import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialLocalFreeCharts
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramResidualChart

/-! # The full original Pi object in actual sheaf chart coordinates

Independent lawful sheaf models and their original primitive-preserving
maps supply all coefficients and edge matrices through the existing C2/G3
classifiers. A retained parameter is an original rank-one module map.
The original fixed, shared, path, extra-equation and unit requirements are
stated separately on these readings. No semantic object or candidate is an
input. The later mark construction discharges the fixed/shared requirements
from the original compatible markings; this file supplies their full object
consumer without identifying the allowed locus with a generated image.
The transparent edge reading is the existing specFreeChartChangeEquiv; its
whole-arrow inverse API is specFreeChartChangeEquiv_left_inv. The final
reader consumes that classifier directly instead of duplicating its inverse theorem.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateFullObject
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (M : ∀ v, SheafPolynomialModel (Spec (.of R)) (P.theory v)
    (P.rank v) (P.degree v).toSheaf)
  (H : ∀ e : P.shape.Edge, SheafPolynomialChange (P.interpretation e) (M e.1) (M e.2.1))
  (frame : ∀ v s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅
    (M v).str.carrier s)
  (parameter : ∀ p : P.Parameter,
    RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶
      (M (P.parameterVertex p)).str.carrier (P.parameterSort p))

/-- The original lawful vertex is extracted in its single chosen frame,
with the original numerical rank and degree bounds. -/
def model (v : P.shape.Vertex) : NaturalModel R (P.theory v) (P.rank v) :=
  SheafPolynomialModel.toSpecNaturalModel (R := R) (T := P.theory v) (rank := P.rank v)
    (P.degree v) (M v) (frame v)

omit [Algebra k R] in
/-- The original numerical degree bound is read at the same fully specified
model head before any coefficient-array subtype is formed. -/
private theorem model_bounded (v : P.shape.Vertex) :
    (model (R := R) P M frame v).val.HasDegreeBounds (P.degree v) :=
  SheafPolynomialModel.toSpecNaturalModel_bounded
    (R := R) (T := P.theory v) (rank := P.rank v) (P.degree v) (M v) (frame v)

/-- Each original rectangular sheaf H uses those same two vertex frames. -/
abbrev edge (e : P.shape.Edge) :
    NaturalLinearPrimitiveChange (P.interpretation e)
      (model (R := R) P M frame e.1) (model (R := R) P M frame e.2.1) :=
  specFreeChartChangeEquiv (R := R) (S := P.theory e.1) (T := P.theory e.2.1)
    (m := P.rank e.1) (n := P.rank e.2.1) (P.degree e.1) (P.degree e.2.1)
    (M e.1) (M e.2.1) (frame e.1) (frame e.2.1) (P.interpretation e) (H e)

/-- A retained parameter is read from its actual rank-one sheaf map, with
precisely the same Gamma-Spec normalization as the primitive and H readings. -/
def parameterValue (p : P.Parameter) : Fin (P.rank (P.parameterVertex p) (P.parameterSort p)) → R :=
  fun j => (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
    (freeChartLinearMapMatrixEquiv (Iso.refl _)
      (frame (P.parameterVertex p) (P.parameterSort p)) (parameter p) j 0)

/-- Every scalar coordinate is extracted from the independent original
models, maps and parameter sections, before imposing any extra condition. -/
def rawData (P : PolynomialDiagramSpec k)
    (M : ∀ v, SheafPolynomialModel (Spec (.of R)) (P.theory v)
      (P.rank v) (P.degree v).toSheaf)
    (H : ∀ e : P.shape.Edge, SheafPolynomialChange (P.interpretation e) (M e.1) (M e.2.1))
    (frame : ∀ v s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅
      (M v).str.carrier s)
    (parameter : ∀ p : P.Parameter,
      RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶
        (M (P.parameterVertex p)).str.carrier (P.parameterSort p)) : P.RawData R where
  coefficients v := (boundedPrimitivePolynomialEquiv
    (R := R) (sig := P.signature v) (rank := P.rank v) (P.degree v)).symm
      ⟨(model (R := R) P M frame v).val, model_bounded (R := R) P M frame v⟩
  matrices e := (edge (R := R) P M H frame e).val.matrices
  parameters := parameterValue (R := R) P M frame parameter

variable (shared : ∀ e, fixedMatrices (P.sharedSorts e) (P.sharedRanks e)
  ((rawData (R := R) P M H frame parameter).matrices e))

/-- The original finite shared-matrix equations produce the full shared
state identities on every coefficient algebra. All model Laws and primitive
preservation have already come from the independent original sheaf data. -/
def naturalData (P : PolynomialDiagramSpec k)
    (M : ∀ v, SheafPolynomialModel (Spec (.of R)) (P.theory v)
      (P.rank v) (P.degree v).toSheaf)
    (H : ∀ e : P.shape.Edge, SheafPolynomialChange (P.interpretation e) (M e.1) (M e.2.1))
    (frame : ∀ v s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅
      (M v).str.carrier s)
    (parameter : ∀ p : P.Parameter,
      RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶
        (M (P.parameterVertex p)).str.carrier (P.parameterSort p))
    (shared : ∀ e, fixedMatrices (P.sharedSorts e) (P.sharedRanks e)
      ((rawData (R := R) P M H frame parameter).matrices e)) : NaturalDiagramData P R where
  models := model (R := R) P M frame
  bounds v := model_bounded (R := R) P M frame v
  edge := edge (R := R) P M H frame
  shared e := (fixesSharedSorts_iff_fixedMatrices (P.sharedSorts e) (P.sharedRanks e)
    (edge (R := R) P M H frame e).val).2 (shared e)
  parameters := parameterValue (R := R) P M frame parameter

omit [Algebra k R] in
/-- Generic extraction of this object reads the very same original arrays,
including every parameter entry; it supplies no independent coordinate point. -/
theorem naturalData_readout :
    (naturalData (R := R) P M H frame parameter shared).readout = rawData (R := R) P M H frame parameter := rfl

variable
  (relations : ∀ r s i j,
    diagramPathMatrix P (rawData (R := R) P M H frame parameter).matrices (P.shape.left r) s i j =
      diagramPathMatrix P (rawData (R := R) P M H frame parameter).matrices (P.shape.right r) s
        (Fin.cast (congrArg (P.rank (P.shape.target r))
          (congrFun (P.relationTyping r).onSort_eq s)) i) j)
  (fixed : ∀ f, FixedPolynomialReduct (P.fixedNames f).val (P.fixedRanks f)
    (model (R := R) P M frame (P.fixedVertex f)).val ((P.fixedData f).baseChange (algebraMap k R)))
  (equations : ∀ i, MvPolynomial.aeval (rawData (R := R) P M H frame parameter).coordinates
    (P.extraEquation i) = 0)
  (units : ∀ i, IsUnit (MvPolynomial.aeval (rawData (R := R) P M H frame parameter).coordinates
    (P.unitValue i)))

omit [Algebra k R] in
/-- The public whole-generator recovery transports any original path
while its natural models and edge families remain abstract. -/
private theorem path_readout {Q : PolynomialDiagramSpec k} (D : NaturalDiagramData Q R)
    {a b : Q.shape.Vertex} (p : Quiver.Path a b) :
    diagramPathFamily Q D.readout.edge p = D.pathFamily p := by
  have edges : D.readout.edge = (fun e => (D.edge e).val) :=
    funext (fun e => D.readout_recovers_edge e)
  exact congrArg (fun E => diagramPathFamily Q E p) edges

omit [Algebra k R] in
/-- The original raw path matrices imply the original path equation on
all algebras, by the existing coefficient-to-state correspondence. -/
private theorem relations_allAlgebras
    (relations : ∀ r s i j,
      diagramPathMatrix P (rawData (R := R) P M H frame parameter).matrices (P.shape.left r) s i j =
        diagramPathMatrix P (rawData (R := R) P M H frame parameter).matrices (P.shape.right r) s
          (Fin.cast (congrArg (P.rank (P.shape.target r))
            (congrFun (P.relationTyping r).onSort_eq s)) i) j)
    (r : P.shape.RelationName)
    (U : Type u) [CommRing U] [Algebra R U]
    (s : (P.signature (P.shape.source r)).SortType)
    (x : Fin (P.rank (P.shape.source r) s) → U)
    (j : Fin (P.rank (P.shape.target r) ((P.pathInterpretation (P.shape.left r)).onSort s))) :
    ((naturalData (R := R) P M H frame parameter shared).pathFamily (P.shape.left r)).app U s x j =
      ((naturalData (R := R) P M H frame parameter shared).pathFamily (P.shape.right r)).app U s x
        (Fin.cast (congrArg (P.rank (P.shape.target r))
          (congrFun (P.relationTyping r).onSort_eq s)) j) := by
  let D := naturalData (R := R) P M H frame parameter shared
  have raw := (D.readout.pathRelation_iff r).1 (relations r) U s x j
  have left := congrArg (fun F : NaturalLinearStateFamily R
      (P.pathInterpretation (P.shape.left r)).onSort
      (P.rank (P.shape.source r)) (P.rank (P.shape.target r)) => F.app U s x j)
    (path_readout D (P.shape.left r))
  have right := congrArg (fun F : NaturalLinearStateFamily R
      (P.pathInterpretation (P.shape.right r)).onSort
      (P.rank (P.shape.source r)) (P.rank (P.shape.target r)) => F.app U s x
        (Fin.cast (congrArg (P.rank (P.shape.target r))
          (congrFun (P.relationTyping r).onSort_eq s)) j))
    (path_readout D (P.shape.right r))
  exact left.symm.trans (raw.trans right)

/-- All conjuncts of Definition 8.5 hold for the same original Pi. The
independent models/H are used directly, raw fixed coefficients give the
entire native reduct, and the extra locus uses their extracted coordinates. -/
def semanticDiagram : SemanticDiagram P R where
  toNaturalDiagramData := naturalData (R := R) P M H frame parameter shared
  relations := relations_allAlgebras (R := R) P M H frame parameter shared relations
  fixed f := (fixedPolynomialReduct_iff_actual_reduct
    (R := R) (S := P.fixedSignature f) (T := P.signature (P.fixedVertex f))
    (rank := P.rank (P.fixedVertex f)) (fixedRank := P.fixedRank f)
    (P.fixedNames f).val (P.fixedRanks f)
    (model (R := R) P M frame (P.fixedVertex f)).val
    ((P.fixedData f).baseChange (algebraMap k R))).1 (fixed f)
  equations := equations
  units := units

/-- Candidate extraction retains all the same Pi coefficients, original H
matrices and parameters, while generating each original unit inverse. -/
def candidate : CandidateDiagram P R :=
  (semanticDiagram (R := R) P M H frame parameter shared relations fixed equations units).toCandidate

/-- The finite chart point is generated from this actual candidate, with
no unrelated scalar point attached to the original sheaf diagram. -/
def chartPoint : P.chart.Point (R := R) :=
  P.chartPointCandidateEquiv.symm
    (candidate (R := R) P M H frame parameter shared relations fixed equations units)

/-- The generated chart point recovers its entire original Pi candidate. -/
theorem chartPoint_recovers :
    P.chartPointCandidateEquiv
      (chartPoint (R := R) P M H frame parameter shared relations fixed equations units) =
        candidate (R := R) P M H frame parameter shared relations fixed equations units :=
  P.chartPointCandidateEquiv.apply_symm_apply _

/-- Candidate evaluation recovers the entire independently read semantic
object, including every fixed reduct, path, parameter and extra condition. -/
theorem candidate_recovers :
    (candidate (R := R) P M H frame parameter shared relations fixed equations units).toSemantic =
      semanticDiagram (R := R) P M H frame parameter shared relations fixed equations units :=
  SemanticDiagram.toCandidate_toSemantic _

end SHIGURE.ConstrainedChanges.PolynomialCandidateFullObject
