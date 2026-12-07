import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalChartObject
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalFixedMark
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFixedModel
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFramedMode

/-! # The same original Pi point generates its actual local models and marks

The input is the original finite chart point. Its existing candidate
correspondence supplies the original coefficients, matrices and constraints
internally. Existing native/sheaf inverses realize each shared vertex once,
every original H and every retained parameter section. The prescribed fixed
source is built from P.fixedData over k and pulled back by the original
coefficient map. Original fixed residuals then generate its actual mark.
Full-object extraction returns the same original candidate and chart point.
Ordinary GL-cocycle/fppf gluing is the subsequent consumer of these local
models and marks, rather than an input to this local construction.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointLocal
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

namespace Realization
variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} (D : NaturalDiagramData P R)

/-- Each independent original native vertex is realized once by the existing
whole spectrum inverse on its literal standard free carriers. -/
def model (v : P.shape.Vertex) :
    SheafPolynomialModel (Spec (.of R)) (P.theory v) (P.rank v) (P.degree v).toSheaf :=
  NaturalModel.toSpecSheafOnCarriers (R := R) (sig := P.signature v)
    (P.rank v) (P.equation v) (D.models v) (P.degree v) (D.bounds v)
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s))
    (fun _ => Iso.refl _)

/-- Every incident generator uses the same original vertex frame. -/
def frame (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅
      (model D v).str.carrier s := Iso.refl _

/-- The existing model inverse recovers the entire independent native vertex. -/
theorem model_recovers (v : P.shape.Vertex) :
    SheafPolynomialModel.toSpecNaturalModel (R := R) (T := P.theory v) (rank := P.rank v)
      (P.degree v) (model D v) (frame D v) = D.models v :=
  NaturalModel.specFreeChart_roundtrip (R := R) (sig := P.signature v)
    (P.rank v) (P.equation v) (D.models v) (P.degree v) (D.bounds v)
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s))
    (fun _ => Iso.refl _)

/-- All original primitive-preserving H are realized between the same
vertices by the existing all-H inverse, including noninvertible maps. -/
def edge (e : P.shape.Edge) :
    SheafPolynomialChange (P.interpretation e) (model D e.1) (model D e.2.1) :=
  (specFreeChartReconstructedChangeEquiv (R := R) (sig₀ := P.signature e.1) (sig₁ := P.signature e.2.1)
    (P.equation e.1) (P.equation e.2.1) (P.rank e.1) (P.rank e.2.1)
    (P.degree e.1) (P.degree e.2.1) (D.models e.1) (D.models e.2.1)
    (D.bounds e.1) (D.bounds e.2.1)
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank e.1 s))
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank e.2.1 s))
    (fun _ => Iso.refl _) (fun _ => Iso.refl _) (P.interpretation e)).symm (D.edge e)

/-- The existing inverse onSort readout recovers the original whole natural
state family before any coefficient condition is transported. -/
private theorem edge_family (e : P.shape.Edge) :
    specFreeChartCarrierNaturalsEquiv (P.rank e.1) (P.rank e.2.1)
      (model D e.1).str.carrier (model D e.2.1).str.carrier
      (frame D e.1) (frame D e.2.1) (P.interpretation e).onSort (edge D e).onSort =
        (D.edge e).val := by
  let E := specFreeChartCarrierNaturalsEquiv (R := R)
    (sig := P.signature e.1) (tau := P.signature e.2.1)
    (P.rank e.1) (P.rank e.2.1)
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank e.1 s))
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank e.2.1 s))
    (fun _ => Iso.refl _) (fun _ => Iso.refl _) (P.interpretation e).onSort
  have raw := specFreeChartReconstructedChangeEquiv_symm_onSort (R := R)
    (sig₀ := P.signature e.1) (sig₁ := P.signature e.2.1)
    (P.equation e.1) (P.equation e.2.1) (P.rank e.1) (P.rank e.2.1)
    (P.degree e.1) (P.degree e.2.1) (D.models e.1) (D.models e.2.1)
    (D.bounds e.1) (D.bounds e.2.1)
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank e.1 s))
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank e.2.1 s))
    (fun _ => Iso.refl _) (fun _ => Iso.refl _) (P.interpretation e) (D.edge e)
  change (edge D e).onSort = E.symm (D.edge e).val at raw
  exact (congrArg E raw).trans (E.apply_symm_apply _)

/-- The retained parameter vector determines its actual rank-one module map. -/
def parameter (p : P.Parameter) :
    RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶
      (model D (P.parameterVertex p)).str.carrier (P.parameterSort p) :=
  (freeSheafLinearMapMatrixEquiv (Spec (.of R)) 1
    (P.rank (P.parameterVertex p) (P.parameterSort p))).symm
      (fun j _ => (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm (D.parameters p j))

/-- The same standard vertex frame reads back the original parameter value. -/
private theorem parameter_recovers (p : P.Parameter)
    (j : Fin (P.rank (P.parameterVertex p) (P.parameterSort p))) :
    PolynomialCandidateFullObject.parameterValue (R := R) P (model D) (frame D) (parameter D) p j =
      D.parameters p j := by
  change (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
    (freeChartLinearMapMatrixEquiv (Iso.refl _)
      (frame D (P.parameterVertex p) (P.parameterSort p)) (parameter D p) j 0) = _
  rw [freeChartLinearMapMatrixEquiv_apply]
  simp only [frame, Iso.refl_hom, Iso.refl_inv]
  have entries := (freeSheafLinearMapMatrixEquiv (Spec (.of R)) 1
    (P.rank (P.parameterVertex p) (P.parameterSort p))).apply_symm_apply
      (fun j (_ : Fin 1) =>
        (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm (D.parameters p j))
  exact (congrArg (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
    (congrFun (congrFun entries j) (0 : Fin 1))).trans
      ((Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.apply_symm_apply _)

/-- All actual extracted primitive, H and parameter coordinates are the
same independent original native readout. No extra chart point is attached. -/
theorem raw_recovers :
    PolynomialCandidateFullObject.rawData (R := R) P (model D) (edge D) (frame D) (parameter D) =
      D.readout := by
  apply PolynomialDiagramSpec.RawData.ext
  · funext v
    change (boundedPrimitivePolynomialEquiv (R := R) (sig := P.signature v)
      (rank := P.rank v) (P.degree v)).symm _ =
        (boundedPrimitivePolynomialEquiv (R := R) (sig := P.signature v)
          (rank := P.rank v) (P.degree v)).symm _
    apply congrArg (boundedPrimitivePolynomialEquiv (R := R) (sig := P.signature v)
      (rank := P.rank v) (P.degree v)).symm
    apply Subtype.ext
    exact congrArg (fun A : NaturalModel R (P.theory v) (P.rank v) => A.val)
      (model_recovers D v)
  · funext e
    have native := (specFreeChartChangeEquiv_carriers (R := R)
      (S := P.theory e.1) (T := P.theory e.2.1) (m := P.rank e.1) (n := P.rank e.2.1)
      (P.degree e.1) (P.degree e.2.1) (model D e.1) (model D e.2.1)
      (frame D e.1) (frame D e.2.1) (P.interpretation e) (edge D e)).trans (edge_family D e)
    exact congrArg NaturalLinearStateFamily.matrices native
  · funext p j
    exact parameter_recovers D p j

end Realization

namespace FixedSource
variable {k R : Type u} [CommRing k] [CommRing R] {K : Signature.{u}}
  [IsEmpty K.Rel] [IsEmpty K.Partial] {ρ : K.SortType → ℕ}

/-- The original relation dictionary also supplies the empty-Law source. -/
local instance sourceRelEmpty : IsEmpty K.emptyTheory.signature.Rel :=
  show IsEmpty K.Rel from inferInstance

/-- The original partial dictionary also supplies the empty-Law source. -/
local instance sourcePartialEmpty : IsEmpty K.emptyTheory.signature.Partial :=
  show IsEmpty K.Partial from inferInstance

/-- The fixed source is the prescribed independent k-structure, pulled back
by the original coefficient map, with the same original generated bound. -/
def over (b : k →+* R) (F : NaturalStructure k K ρ) :
    SheafPolynomialModel (Spec (.of R)) K.emptyTheory ρ
      (PolynomialCandidateOriginalFixed.degree F).toSheaf :=
  (PolynomialCandidateOriginalFixed.sheafModel F).pullback (Spec.map (CommRingCat.ofHom b))

/-- The fixed source uses its original canonical pulled standard frame. -/
def frame (b : k →+* R) (F : NaturalStructure k K ρ) (s : K.SortType) :
    RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (ρ s) ≅ (over b F).str.carrier s :=
  canonicalPulledFrame ρ (PolynomialCandidateOriginalFixed.sheafModel F).str.carrier
    (PolynomialCandidateOriginalFixed.frame F) (Spec.map (CommRingCat.ofHom b)) s

/-- Whole coefficient pullback and the fixed-source inverse recover exactly
the independently prescribed fixed k-data after its original base change. -/
theorem recovers (b : k →+* R) (F : NaturalStructure k K ρ) :
    (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := K.emptyTheory) (rank := ρ)
      (PolynomialCandidateOriginalFixed.degree F) (over b F) (frame b F)).val = F.baseChange b := by
  change (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := K.emptyTheory) (rank := ρ)
    (PolynomialCandidateOriginalFixed.degree F)
    ((PolynomialCandidateOriginalFixed.sheafModel F).pullback (Spec.map (CommRingCat.ofHom b)))
    (canonicalPulledFrame ρ (PolynomialCandidateOriginalFixed.sheafModel F).str.carrier
      (PolynomialCandidateOriginalFixed.frame F) (Spec.map (CommRingCat.ofHom b)))).val = F.baseChange b
  rw [SheafPolynomialModel.toSpecNaturalModel_pullback, NaturalModel.baseChange_val]
  exact congrArg (fun A : NaturalStructure k K ρ => A.baseChange b)
    (PolynomialCandidateOriginalFixed.chart_structure F)

end FixedSource

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k) (x : P.chart.Point (R := R))

/-- The existing chart correspondence reads the original raw point into its
native models and H internally; no finished native diagram is an input. -/
abbrev native : NaturalDiagramData P R := (P.chartPointCandidateEquiv x).toNaturalData

/-- The actual model/H/parameter readout retains every entry of the original
point's own candidate, with the same original vertex and generator indices. -/
theorem raw_recovers :
    PolynomialCandidateFullObject.rawData (R := R) P
      (Realization.model (native P x)) (Realization.edge (native P x))
      (Realization.frame (native P x)) (Realization.parameter (native P x)) =
        (P.chartPointCandidateEquiv x).data :=
  (Realization.raw_recovers (native P x)).trans
    (CandidateDiagram.toNaturalData_readout (P.chartPointCandidateEquiv x))

/-- Original shared matrix entries are generated from x.property through
the same original candidate and the actual whole-coordinate recovery. -/
theorem shared : ∀ e, fixedMatrices (P.sharedSorts e) (P.sharedRanks e)
    ((PolynomialCandidateFullObject.rawData (R := R) P
      (Realization.model (native P x)) (Realization.edge (native P x))
      (Realization.frame (native P x)) (Realization.parameter (native P x))).matrices e) := by
  intro e s hs i j
  exact (congrArg (fun z : P.RawData R => z.matrices e s i j) (raw_recovers P x)).trans
    ((P.chartPointCandidateEquiv x).shared e s hs i j)

/-- Every original named path equation is the original point's full matrix
relation, retained by the same actual-coordinate recovery. -/
theorem relations : ∀ r s i j,
    diagramPathMatrix P
      (PolynomialCandidateFullObject.rawData (R := R) P
        (Realization.model (native P x)) (Realization.edge (native P x))
        (Realization.frame (native P x)) (Realization.parameter (native P x))).matrices
      (P.shape.left r) s i j =
    diagramPathMatrix P
      (PolynomialCandidateFullObject.rawData (R := R) P
        (Realization.model (native P x)) (Realization.edge (native P x))
        (Realization.frame (native P x)) (Realization.parameter (native P x))).matrices
      (P.shape.right r) s
      (Fin.cast (congrArg (P.rank (P.shape.target r))
        (congrFun (P.relationTyping r).onSort_eq s)) i) j := by
  intro r s i j
  have left := congrArg (fun z : P.RawData R =>
    diagramPathMatrix P z.matrices (P.shape.left r) s i j) (raw_recovers P x)
  have right := congrArg (fun z : P.RawData R =>
    diagramPathMatrix P z.matrices (P.shape.right r) s
      (Fin.cast (congrArg (P.rank (P.shape.target r))
        (congrFun (P.relationTyping r).onSort_eq s)) i) j) (raw_recovers P x)
  exact left.trans (((P.chartPointCandidateEquiv x).relations r s i j).trans right.symm)

/-- The actual extracted vertex has exactly the original fixed residuals
of x; it is not used to define a new fixed source structure. -/
theorem fixed (f : P.FixedBlock) :
    FixedPolynomialReduct (P.fixedNames f).val (P.fixedRanks f)
      (PolynomialCandidateFullObject.model (R := R) P (Realization.model (native P x))
        (Realization.frame (native P x)) (P.fixedVertex f)).val
      ((P.fixedData f).baseChange (algebraMap k R)) := by
  have original := congrArg Subtype.val (Realization.model_recovers (native P x) (P.fixedVertex f))
  exact Eq.mpr (congrArg (fun A : NaturalStructure R (P.signature (P.fixedVertex f)) (P.rank (P.fixedVertex f)) =>
    FixedPolynomialReduct (P.fixedNames f).val (P.fixedRanks f) A
      ((P.fixedData f).baseChange (algebraMap k R))) original)
    ((P.chartPointCandidateEquiv x).fixed f)

/-- Each actual fixed mark is generated from the original fixed residuals
and the independently built prescribed k-source, in the same vertex frame. -/
def fixedMark (f : P.FixedBlock) :=
  let F := FixedSource.over (algebraMap k R) (P.fixedData f)
  let A := Realization.model (native P x) (P.fixedVertex f)
  let a := FixedSource.frame (algebraMap k R) (P.fixedData f)
  let b := Realization.frame (native P x) (P.fixedVertex f)
  have fixedSource := FixedSource.recovers (algebraMap k R) (P.fixedData f)
  have coefficients := Eq.mpr (congrArg (fun Q : NaturalStructure R (P.fixedSignature f) (P.fixedRank f) =>
    FixedPolynomialReduct (P.fixedNames f).val (P.fixedRanks f)
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := P.theory (P.fixedVertex f))
        (rank := P.rank (P.fixedVertex f)) (P.degree (P.fixedVertex f)) A b).val Q) fixedSource)
    (fixed P x f)
  PolynomialCandidateLocalFixedMark.endpoint (R := R) (K := P.fixedSignature f)
    (T := P.theory (P.fixedVertex f)) (P.fixedNames f) (P.rank (P.fixedVertex f))
    (P.fixedRank f) (P.fixedRanks f) (PolynomialCandidateOriginalFixed.degree (P.fixedData f))
    (P.degree (P.fixedVertex f)) F A a b coefficients

/-- The original additional polynomial equations hold on the same complete
actual readout, rather than on an unrelated chosen scalar point. -/
theorem equations : ∀ i, MvPolynomial.aeval
    (PolynomialCandidateFullObject.rawData (R := R) P
      (Realization.model (native P x)) (Realization.edge (native P x))
      (Realization.frame (native P x)) (Realization.parameter (native P x))).coordinates
    (P.extraEquation i) = 0 := by
  intro i
  exact (congrArg (fun z : P.RawData R => MvPolynomial.aeval z.coordinates (P.extraEquation i))
    (raw_recovers P x)).trans ((P.chartPointCandidateEquiv x).equations i)

/-- The original point's unit equations supply the same actual extracted
unit values, including the zero-ring case. -/
theorem units : ∀ i, IsUnit (MvPolynomial.aeval
    (PolynomialCandidateFullObject.rawData (R := R) P
      (Realization.model (native P x)) (Realization.edge (native P x))
      (Realization.frame (native P x)) (Realization.parameter (native P x))).coordinates
    (P.unitValue i)) := by
  intro i
  have values := congrArg (fun z : P.RawData R => MvPolynomial.aeval z.coordinates (P.unitValue i))
    (raw_recovers P x)
  exact Eq.mpr (congrArg IsUnit values)
    (isUnit_iff_exists_inv'.mpr ⟨(P.chartPointCandidateEquiv x).unitInverse i,
      (P.chartPointCandidateEquiv x).unitEquation i⟩)

/-- The three accepted constructions are consumed at one original Pi point:
all original local models/H, fixed/shared conditions, parameters and extra
locus form the actual full independent semantic object. -/
def semantic : SemanticDiagram P R :=
  PolynomialCandidateFullObject.semanticDiagram (R := R) P
    (Realization.model (native P x)) (Realization.edge (native P x))
    (Realization.frame (native P x)) (Realization.parameter (native P x))
    (shared P x) (relations P x) (fixed P x) (equations P x) (units P x)

/-- Full candidate extraction reads the very same raw point with its own
unique original inverse variables; no candidate is supplied as input. -/
def candidate : CandidateDiagram P R := (semantic P x).toCandidate

/-- The actual full semantic object has the same complete original native
data as evaluation of x's original candidate. -/
theorem semantic_recovers : (semantic P x) = (P.chartPointCandidateEquiv x).toSemantic := by
  apply SemanticDiagram.eq_of_naturalData_eq
  apply NaturalDiagramData.eq_of_readout_eq
  exact (PolynomialCandidateFullObject.naturalData_readout (R := R) P
    (Realization.model (native P x)) (Realization.edge (native P x))
    (Realization.frame (native P x)) (Realization.parameter (native P x)) (shared P x)).trans
      ((raw_recovers P x).trans (CandidateDiagram.toNaturalData_readout (P.chartPointCandidateEquiv x)).symm)

/-- Both the complete original raw array and every unit inverse are recovered. -/
theorem candidate_recovers : candidate P x = P.chartPointCandidateEquiv x :=
  (congrArg (fun D : SemanticDiagram P R => D.toCandidate) (semantic_recovers P x)).trans
    (CandidateDiagram.toSemantic_toCandidate (P.chartPointCandidateEquiv x))

/-- The generated chart point is exactly the original syntax input. -/
theorem point_recovers : P.chartPointCandidateEquiv.symm (candidate P x) = x :=
  (congrArg P.chartPointCandidateEquiv.symm (candidate_recovers P x)).trans
    (P.chartPointCandidateEquiv.symm_apply_apply x)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointLocal
