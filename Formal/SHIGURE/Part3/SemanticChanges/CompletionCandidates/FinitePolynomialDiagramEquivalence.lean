import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramSemantics
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureLinearCriterion

/-! # Whole-object recovery for finite polynomial diagrams

Candidate data consists of unrestricted bounded primitive arrays, full edge
matrices and retained parameter values. Its original residual equations are
imposed before any vertex is made lawful. Evaluation and generic extraction
recover every original model, natural state map and scalar entry. Unit
inverses are uniquely reconstructed from the stated unit conditions.
-/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates

open CategoryTheory PolynomialRealizations MvPolynomial

variable {k R : Type u} [CommRing k] [CommRing R]

/-- Matrix products follow the same original paths and interpretation transports
as the independent state families. -/
def diagramPathMatrix (P : PolynomialDiagramSpec k)
    (M : (e : P.shape.Edge) → StateMatrices R (P.interpretation e).onSort
      (P.rank e.1) (P.rank e.2.1))
    {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    StateMatrices R (P.pathInterpretation p).onSort (P.rank a) (P.rank b) :=
  @Quiver.Path.rec P.shape.Vertex P.shape.quiver a
    (fun b p => StateMatrices R (P.pathInterpretation p).onSort (P.rank a) (P.rank b))
    (cast (congrArg (fun i : Interpretation (P.theory a) (P.theory a) =>
      StateMatrices R i.onSort (P.rank a) (P.rank a)) (P.pathInterpretation_nil a).symm)
        (StateMatrices.identity R (P.rank a)))
    (fun {b c} p e ih =>
      cast (congrArg (fun i : Interpretation (P.theory a) (P.theory c) =>
        StateMatrices R i.onSort (P.rank a) (P.rank c)) (P.pathInterpretation_cons p e).symm)
          ((M ⟨b, c, e⟩).comp ih)) b p

/-- Evaluating an interpretation-transported matrix transports the same whole natural family. -/
private theorem matrix_cast_toNatural {P : PolynomialDiagramSpec k}
    {a b : P.shape.Vertex} {i j : Interpretation (P.theory a) (P.theory b)}
    (same : i = j) (M : StateMatrices R i.onSort (P.rank a) (P.rank b)) :
    (cast (congrArg (fun v : Interpretation (P.theory a) (P.theory b) =>
      StateMatrices R v.onSort (P.rank a) (P.rank b)) same) M).toNatural =
        cast (congrArg (fun v : Interpretation (P.theory a) (P.theory b) =>
          NaturalLinearStateFamily R v.onSort (P.rank a) (P.rank b)) same) M.toNatural := by
  cases same
  rfl

/-- Every matrix path evaluates as the original composition on every algebra. -/
theorem diagramPathMatrix_toNatural (P : PolynomialDiagramSpec k)
    (M : (e : P.shape.Edge) → StateMatrices R (P.interpretation e).onSort
      (P.rank e.1) (P.rank e.2.1)) {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    (diagramPathMatrix P M p).toNatural =
      diagramPathFamily P (fun e => (M e).toNatural) p := by
  induction p with
  | nil =>
    simp only [diagramPathMatrix, diagramPathFamily]
    rw [matrix_cast_toNatural (P.pathInterpretation_nil _).symm,
      StateMatrices.toNatural_identity]
  | @cons b c p e ih =>
    simp only [diagramPathMatrix, diagramPathFamily]
    rw [matrix_cast_toNatural (P.pathInterpretation_cons p e).symm,
      StateMatrices.toNatural_comp]
    exact congrArg
      (fun H : NaturalLinearStateFamily R (P.pathInterpretation p).onSort (P.rank a) (P.rank b) =>
        cast (congrArg (fun i : Interpretation (P.theory a) (P.theory c) =>
          NaturalLinearStateFamily R i.onSort (P.rank a) (P.rank c))
            (P.pathInterpretation_cons p e).symm) ((M ⟨b, c, e⟩).toNatural.comp H)) ih

/-- Pointwise readout keeps the same original interpretation and rank casts. -/
theorem diagramPathMatrix_toNatural_apply (P : PolynomialDiagramSpec k)
    (M : (e : P.shape.Edge) → StateMatrices R (P.interpretation e).onSort
      (P.rank e.1) (P.rank e.2.1)) {a b : P.shape.Vertex} (p : Quiver.Path a b)
    (S : Type u) [CommRing S] [Algebra R S] (s : (P.signature a).SortType)
    (x : Fin (P.rank a s) → S)
    (j : Fin (P.rank b ((P.pathInterpretation p).onSort s))) :
    (diagramPathMatrix P M p).toNatural.app S s x j =
      (diagramPathFamily P (fun e => (M e).toNatural) p).app S s x j :=
  congrArg (fun H : NaturalLinearStateFamily R (P.pathInterpretation p).onSort
    (P.rank a) (P.rank b) => H.app S s x j) (diagramPathMatrix_toNatural P M p)

/-- Generic extraction keeps the whole matrix of every original path. -/
theorem diagramPathMatrix_extract (P : PolynomialDiagramSpec k)
    (H : (e : P.shape.Edge) → NaturalLinearStateFamily R (P.interpretation e).onSort
      (P.rank e.1) (P.rank e.2.1)) {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    diagramPathMatrix P (fun e => (H e).matrices) p =
      (diagramPathFamily P H p).matrices := by
  have h := congrArg NaturalLinearStateFamily.matrices
    (diagramPathMatrix_toNatural P (fun e => (H e).matrices) p)
  simpa only [StateMatrices.matrices_toNatural,
    NaturalLinearStateFamily.toNatural_matrices] using h

/-- Typed matrix equality is equivalent to equality on every coefficient
algebra. The original sort correspondence, including any permutation, is kept. -/
theorem stateMatrices_eq_iff_all_algebras {σ τ : Type u} {f g : σ → τ}
    {m : σ → ℕ} {n : τ → ℕ} (same : f = g)
    (M : StateMatrices R f m n) (N : StateMatrices R g m n) :
    (∀ s i j, M s i j = N s (Fin.cast (congrArg n (congrFun same s)) i) j) ↔
      ∀ (S : Type u) [CommRing S] [Algebra R S] (s : σ) (x : Fin (m s) → S)
        (i : Fin (n (f s))),
        M.toNatural.app S s x i =
          N.toNatural.app S s x (Fin.cast (congrArg n (congrFun same s)) i) := by
  cases same
  constructor
  · intro h
    have eq : M = N := by funext s i j; exact h s i j
    cases eq
    intros
    rfl
  · intro h
    have eq : M.toNatural = N.toNatural := by
      apply NaturalLinearStateFamily.ext
      intro S inst alg s x
      funext i
      exact h S s x i
    have matrices := congrArg NaturalLinearStateFamily.matrices eq
    rw [StateMatrices.matrices_toNatural, StateMatrices.matrices_toNatural] at matrices
    intro s i j
    exact congrFun (congrFun (congrFun matrices s) i) j

namespace PolynomialDiagramSpec.RawData

variable {P : PolynomialDiagramSpec k} (x : P.RawData R)

/-- Raw primitive evaluation is constructed before imposing any Law. -/
def vertex (v : P.shape.Vertex) : NaturalStructure R (P.signature v) (P.rank v) :=
  (boundedPrimitivePolynomialEquiv (P.degree v) (x.coefficients v)).val

/-- The actual primitive degree bounds follow from the original bounded array. -/
theorem vertex_bounds (v : P.shape.Vertex) :
    (x.vertex v).HasDegreeBounds (P.degree v) :=
  (boundedPrimitivePolynomialEquiv (P.degree v) (x.coefficients v)).property

/-- Extend the independently supplied full matrix of this generator. -/
abbrev edge (e : P.shape.Edge) := (x.matrices e).toNatural

/-- The original raw scalar coordinates, before unit inverse variables. -/
abbrev coordinates : P.Coordinate → R := P.rawCoordinateEquiv R x

/-- The coefficient-side path equations are exactly the independent all-algebra
state equations, retaining all entries and all original rank casts. -/
theorem pathRelation_iff (r : P.shape.RelationName) :
    (∀ s i j,
      diagramPathMatrix P x.matrices (P.shape.left r) s i j =
        diagramPathMatrix P x.matrices (P.shape.right r) s
          (Fin.cast (congrArg (P.rank (P.shape.target r))
            (congrFun (P.relationTyping r).onSort_eq s)) i) j) ↔
      ∀ (S : Type u) [CommRing S] [Algebra R S]
        (s : (P.signature (P.shape.source r)).SortType)
        (v : Fin (P.rank (P.shape.source r) s) → S)
        (i : Fin (P.rank (P.shape.target r) ((P.pathInterpretation (P.shape.left r)).onSort s))),
        (diagramPathFamily P x.edge (P.shape.left r)).app S s v i =
          (diagramPathFamily P x.edge (P.shape.right r)).app S s v
            (Fin.cast (congrArg (P.rank (P.shape.target r))
              (congrFun (P.relationTyping r).onSort_eq s)) i) := by
  have h := stateMatrices_eq_iff_all_algebras (R := R) (P.relationTyping r).onSort_eq
    (diagramPathMatrix P x.matrices (P.shape.left r))
    (diagramPathMatrix P x.matrices (P.shape.right r))
  constructor
  · intro hm S inst alg s v i
    exact (diagramPathMatrix_toNatural_apply P x.matrices (P.shape.left r) S s v i).symm.trans
      ((h.1 hm S s v i).trans
        (diagramPathMatrix_toNatural_apply P x.matrices (P.shape.right r) S s v
          (Fin.cast (congrArg (P.rank (P.shape.target r))
            (congrFun (P.relationTyping r).onSort_eq s)) i)))
  · intro hs
    apply h.2
    intro S inst alg s v i
    exact (diagramPathMatrix_toNatural_apply P x.matrices (P.shape.left r) S s v i).trans
      ((hs S s v i).trans
        (diagramPathMatrix_toNatural_apply P x.matrices (P.shape.right r) S s v
          (Fin.cast (congrArg (P.rank (P.shape.target r))
            (congrFun (P.relationTyping r).onSort_eq s)) i)).symm)

end PolynomialDiagramSpec.RawData

namespace NaturalDiagramData

variable {P : PolynomialDiagramSpec k}

/-- Bounded coefficient readout recovers the independently supplied vertex structure. -/
private theorem readout_vertex (D : NaturalDiagramData P R) (v : P.shape.Vertex) :
    D.readout.vertex v = (D.models v).val := D.readout_recovers_vertex v

/-- The state-matrix equivalence recovers every independently supplied generator family. -/
private theorem readout_edges (D : NaturalDiagramData P R) :
    D.readout.edge = (fun e => (D.edge e).val) := by
  funext e
  exact D.readout_recovers_edge e

/-- Generator recovery preserves the independent natural family along every original path. -/
private theorem readout_pathFamily (D : NaturalDiagramData P R)
    {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    diagramPathFamily P D.readout.edge p = D.pathFamily p :=
  congrArg (fun H => diagramPathFamily P H p) (readout_edges D)

end NaturalDiagramData

variable [Algebra k R]

/-- The independent coefficient-and-matrix candidates of Definition 8.5.
All monomial coefficients remain quantified in the actual residual equations. -/
structure CandidateDiagram (P : PolynomialDiagramSpec k) (R : Type u)
    [CommRing R] [Algebra k R] where
  data : P.RawData R
  laws : ∀ v l j ν, coeff ν ((P.equation v l).residual (data.vertex v) j) = 0
  total : ∀ e f j ν, coeff ν (totalStructureLinearResidual (P.interpretation e)
    (data.vertex e.1) (data.vertex e.2.1) (data.matrices e) f j) = 0
  quantity : ∀ e q j ν, coeff ν (quantityStructureLinearResidual (P.interpretation e)
    (data.vertex e.1) (data.vertex e.2.1) (data.matrices e) q j) = 0
  shared : ∀ e, fixedMatrices (P.sharedSorts e) (P.sharedRanks e) (data.matrices e)
  relations : ∀ r s i j,
    diagramPathMatrix P data.matrices (P.shape.left r) s i j =
      diagramPathMatrix P data.matrices (P.shape.right r) s
        (Fin.cast (congrArg (P.rank (P.shape.target r))
          (congrFun (P.relationTyping r).onSort_eq s)) i) j
  fixed : ∀ f, FixedPolynomialReduct (P.fixedNames f).val (P.fixedRanks f)
    (data.vertex (P.fixedVertex f)) ((P.fixedData f).baseChange (algebraMap k R))
  equations : ∀ i, aeval data.coordinates (P.extraEquation i) = 0
  unitInverse : P.UnitName → R
  unitEquation : ∀ i, unitInverse i * aeval data.coordinates (P.unitValue i) = 1

namespace CandidateDiagram

variable {P : PolynomialDiagramSpec k} (c : CandidateDiagram P R)

/-- Original Law coefficients construct each actual model, rather than
presuming Lawfulness of the universal primitive family. -/
def model (v : P.shape.Vertex) : NaturalModel R (P.theory v) (P.rank v) :=
  naturalModelOfResidualCoefficients (P.equation v) (c.data.vertex v) (c.laws v)

/-- Original primitive residuals construct the actual natural model changes. -/
def change (e : P.shape.Edge) :
    NaturalLinearPrimitiveChange (P.interpretation e) (c.model e.1) (c.model e.2.1) :=
  ⟨c.data.edge e,
    (structureLinearPreservesAll_models_iff (P.interpretation e) (c.model e.1)
      (c.model e.2.1) (c.data.edge e)).1
        ((structureLinearPreservesAll_iff_coeff_zero (P.interpretation e)
          (c.data.vertex e.1) (c.data.vertex e.2.1) (c.data.matrices e)).2
            ⟨c.total e, c.quantity e⟩)⟩

/-- Evaluation retains the complete originally given arrays and matrices. -/
def toNaturalData : NaturalDiagramData P R where
  models := c.model
  bounds v := c.data.vertex_bounds v
  edge := c.change
  shared e := (fixedMatrices_iff_fixesSharedSorts
    (P.sharedSorts e) (P.sharedRanks e) (c.data.matrices e)).1 (c.shared e)
  parameters := c.data.parameters

/-- Extracting evaluated data recovers all original primitive, edge and
parameter entries simultaneously. -/
theorem toNaturalData_readout : c.toNaturalData.readout = c.data := by
  apply PolynomialDiagramSpec.RawData.ext
  · funext v
    change (boundedPrimitivePolynomialEquiv (P.degree v)).symm
      (boundedPrimitivePolynomialEquiv (P.degree v) (c.data.coefficients v)) =
        c.data.coefficients v
    exact (boundedPrimitivePolynomialEquiv (P.degree v)).left_inv _
  · funext e
    exact StateMatrices.matrices_toNatural (c.data.matrices e)
  · rfl

/-- Every extracted raw scalar coordinate is the original candidate entry. -/
theorem toNaturalData_coordinates : c.toNaturalData.coordinates = c.data.coordinates := by
  change P.rawCoordinateEquiv R c.toNaturalData.readout = P.rawCoordinateEquiv R c.data
  rw [c.toNaturalData_readout]

/-- Candidate evaluation is an actual independent semantic object, including
the original path, fixed-data, equation and unit conditions. -/
def toSemantic : SemanticDiagram P R where
  toNaturalDiagramData := c.toNaturalData
  relations r S _ _ s x j := (c.data.pathRelation_iff r).1 (c.relations r) S s x j
  fixed f := (fixedPolynomialReduct_iff_actual_reduct (P.fixedNames f).val (P.fixedRanks f)
    (c.data.vertex (P.fixedVertex f)) ((P.fixedData f).baseChange (algebraMap k R))).1 (c.fixed f)
  equations i := by
    rw [c.toNaturalData_coordinates]
    exact c.equations i
  units i := by
    rw [c.toNaturalData_coordinates]
    exact isUnit_iff_exists_inv'.mpr ⟨c.unitInverse i, c.unitEquation i⟩

end CandidateDiagram

namespace SemanticDiagram

variable {P : PolynomialDiagramSpec k} (D : SemanticDiagram P R)

/-- Every independent semantic object supplies its full coefficient candidate. -/
def toCandidate : CandidateDiagram P R where
  data := D.toNaturalDiagramData.readout
  laws v l j ν := by
    have same := congrArg (fun A : NaturalStructure R (P.signature v) (P.rank v) =>
      coeff ν ((P.equation v l).residual A j))
        (NaturalDiagramData.readout_vertex D.toNaturalDiagramData v)
    exact same.trans ((equationTheory_holds_all_iff_coeff_zero (P.equation v)
      (D.models v).val).1 (D.models v).property l j ν)
  total e f j ν := by
    change coeff ν (totalStructureLinearResidual (P.interpretation e)
      (D.toNaturalDiagramData.readout.vertex e.1)
      (D.toNaturalDiagramData.readout.vertex e.2.1) (D.edge e).val.matrices f j) = 0
    have same := congrArg₂ (fun
      (A : NaturalStructure R (P.signature e.1) (P.rank e.1))
      (B : NaturalStructure R (P.signature e.2.1) (P.rank e.2.1)) =>
        coeff ν (totalStructureLinearResidual (P.interpretation e)
          A B (D.edge e).val.matrices f j))
      (NaturalDiagramData.readout_vertex D.toNaturalDiagramData e.1)
      (NaturalDiagramData.readout_vertex D.toNaturalDiagramData e.2.1)
    apply same.trans
    exact ((linearPreservesAll_iff_coeff_zero (P.interpretation e)
      (D.models e.1) (D.models e.2.1) (D.edge e).val.matrices).1 (by
        rw [NaturalLinearStateFamily.toNatural_matrices]
        exact (D.edge e).property)).1 f j ν
  quantity e q j ν := by
    change coeff ν (quantityStructureLinearResidual (P.interpretation e)
      (D.toNaturalDiagramData.readout.vertex e.1)
      (D.toNaturalDiagramData.readout.vertex e.2.1) (D.edge e).val.matrices q j) = 0
    have same := congrArg₂ (fun
      (A : NaturalStructure R (P.signature e.1) (P.rank e.1))
      (B : NaturalStructure R (P.signature e.2.1) (P.rank e.2.1)) =>
        coeff ν (quantityStructureLinearResidual (P.interpretation e)
          A B (D.edge e).val.matrices q j))
      (NaturalDiagramData.readout_vertex D.toNaturalDiagramData e.1)
      (NaturalDiagramData.readout_vertex D.toNaturalDiagramData e.2.1)
    apply same.trans
    exact ((linearPreservesAll_iff_coeff_zero (P.interpretation e)
      (D.models e.1) (D.models e.2.1) (D.edge e).val.matrices).1 (by
        rw [NaturalLinearStateFamily.toNatural_matrices]
        exact (D.edge e).property)).2 q j ν
  shared e := (fixesSharedSorts_iff_fixedMatrices (P.sharedSorts e)
    (P.sharedRanks e) (D.edge e).val).1 (D.shared e)
  relations r := by
    apply (D.toNaturalDiagramData.readout.pathRelation_iff r).2
    intro S inst alg s x j
    have left := congrArg (fun H : NaturalLinearStateFamily R
      (P.pathInterpretation (P.shape.left r)).onSort
      (P.rank (P.shape.source r)) (P.rank (P.shape.target r)) => H.app S s x j)
        (NaturalDiagramData.readout_pathFamily D.toNaturalDiagramData (P.shape.left r))
    have right := congrArg (fun H : NaturalLinearStateFamily R
      (P.pathInterpretation (P.shape.right r)).onSort
      (P.rank (P.shape.source r)) (P.rank (P.shape.target r)) => H.app S s x
        (Fin.cast (congrArg (P.rank (P.shape.target r))
          (congrFun (P.relationTyping r).onSort_eq s)) j))
      (NaturalDiagramData.readout_pathFamily D.toNaturalDiagramData (P.shape.right r))
    exact left.trans ((D.relations r S s x j).trans right.symm)
  fixed f := by
    exact Eq.mpr (congrArg (fun A : NaturalStructure R
      (P.signature (P.fixedVertex f)) (P.rank (P.fixedVertex f)) =>
        FixedPolynomialReduct (P.fixedNames f).val (P.fixedRanks f) A
          ((P.fixedData f).baseChange (algebraMap k R)))
      (NaturalDiagramData.readout_vertex D.toNaturalDiagramData (P.fixedVertex f)))
        (D.fixedPolynomialReduct f)
  equations := D.equations
  unitInverse i := ↑((D.units i).unit⁻¹)
  unitEquation i := (D.units i).val_inv_mul

end SemanticDiagram

namespace NaturalDiagramData

variable {P : PolynomialDiagramSpec k}

omit [Algebra k R] in
/-- All original models, natural maps and parameters are determined by the
complete generic readout, not by a selected generated representative. -/
theorem eq_of_readout_eq {D E : NaturalDiagramData P R} (same : D.readout = E.readout) : D = E := by
  have models : D.models = E.models := by
    funext v
    apply Subtype.ext
    have h := congrArg (fun c =>
      (boundedPrimitivePolynomialEquiv (P.degree v) c).val)
        (congrArg (fun x : P.RawData R => x.coefficients v) same)
    exact (D.readout_recovers_vertex v).symm.trans (h.trans (E.readout_recovers_vertex v))
  cases D with
  | mk dm db de ds dp =>
    cases E with
    | mk em eb ee es ep =>
      cases models
      have edges : de = ee := by
        funext e
        apply Subtype.ext
        apply NaturalLinearStateFamily.matrices_injective
        exact congrArg (fun x : P.RawData R => x.matrices e) same
      have parameters : dp = ep := congrArg (fun x : P.RawData R => x.parameters) same
      cases edges
      cases parameters
      rfl

end NaturalDiagramData

namespace SemanticDiagram

variable {P : PolynomialDiagramSpec k}

/-- The genuine underlying natural data determines the whole semantic object. -/
theorem eq_of_naturalData_eq {D E : SemanticDiagram P R}
    (same : D.toNaturalDiagramData = E.toNaturalDiagramData) : D = E := by
  cases D
  cases E
  cases same
  rfl

/-- Extraction followed by evaluation recovers every original semantic field. -/
theorem toCandidate_toSemantic (D : SemanticDiagram P R) : D.toCandidate.toSemantic = D := by
  apply eq_of_naturalData_eq
  apply NaturalDiagramData.eq_of_readout_eq
  exact CandidateDiagram.toNaturalData_readout D.toCandidate

end SemanticDiagram

namespace CandidateDiagram

variable {P : PolynomialDiagramSpec k}

/-- Full data and inverse entries determine a candidate; the remaining fields
are its original equations rather than additional choices. -/
theorem eq_of_data_inverse_eq {c d : CandidateDiagram P R}
    (same : c.data = d.data) (inverse : c.unitInverse = d.unitInverse) : c = d := by
  cases c
  cases d
  cases same
  cases inverse
  rfl

/-- Evaluation followed by extraction recovers every candidate entry. Units
cancel over every commutative ring, including the zero ring. -/
theorem toSemantic_toCandidate (c : CandidateDiagram P R) : c.toSemantic.toCandidate = c := by
  have data : c.toSemantic.toCandidate.data = c.data := c.toNaturalData_readout
  apply eq_of_data_inverse_eq data
  funext i
  have left := c.toSemantic.toCandidate.unitEquation i
  change c.toSemantic.toCandidate.unitInverse i *
    aeval c.toSemantic.toCandidate.data.coordinates (P.unitValue i) = 1 at left
  rw [data] at left
  have unit : IsUnit (aeval c.data.coordinates (P.unitValue i)) :=
    isUnit_iff_exists_inv'.mpr ⟨c.unitInverse i, c.unitEquation i⟩
  exact unit.mul_right_cancel (left.trans (c.unitEquation i).symm)

end CandidateDiagram

/-- The complete coefficient/matrix object correspondence at the original
fixed translation index, including fixed data, parameters and unit inverses. -/
def candidateDiagramObjectEquiv (P : PolynomialDiagramSpec k) :
    CandidateDiagram P R ≃ SemanticDiagram P R where
  toFun := CandidateDiagram.toSemantic
  invFun := SemanticDiagram.toCandidate
  left_inv := CandidateDiagram.toSemantic_toCandidate
  right_inv := SemanticDiagram.toCandidate_toSemantic

end SHIGURE.SemanticChanges.CompletionCandidates
