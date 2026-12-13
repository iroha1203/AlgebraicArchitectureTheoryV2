import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerLinearCandidates
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramResidualChart
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPrimitiveBasicExamples

/-! # Positive and negative native ledger candidates

The positive family is defined over every commutative ring, including zero
rings. The negative integer tuple fails the actual primitive predicate, not
just a syntactic coefficient test.
-/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates

variable {R : Type u} [CommRing R]

/-- All fixed-sum-projection coefficients with arbitrary splitting and compaction. -/
def ledgerSplitCoefficients (lam mu : R) : LedgerCoefficients R :=
  ⟨![1, 1, lam, 1 - lam, mu, -mu], by
    constructor <;> simp⟩

/-- This positive example is an independent all-algebra semantic ledger object. -/
def ledgerSplitData (lam mu : R) : LedgerLinearData R :=
  ledgerLinearEquiv (ledgerSplitCoefficients lam mu)

/-- The positive example satisfies the original translated primitive predicate
on every coefficient algebra, with both fixed-sort identities retained. -/
theorem ledgerSplit_native_preserves (lam mu : R)
    (S : Type u) [CommRing S] [Algebra R S] :
    PrimitivePreserves CopyingLedgerExamples.interpretation
      ((ledgerSplitData lam mu).val.sourceModel S)
      (CopyingLedgerExamples.atomicModel S)
      ((ledgerSplitData lam mu).val.nativeMaps S) :=
  ((ledgerSplitData lam mu).val.admissible_iff_native_preserves).1
    (ledgerSplitData lam mu).property S

/-- The state component is the actual sum of the original two coordinates. -/
theorem ledgerSplit_nativeArrow_state (lam mu : R)
    (S : Type u) [CommRing S] [Algebra R S] (v : Fin 2 → S) :
    ((ledgerSplitData lam mu).nativeArrow S).hom.onSort
      CopyingProjectionExamples.SortName.state v = v 0 + v 1 := by
  change (ledgerRawOfCoefficients (ledgerSplitCoefficients lam mu).val).read S v = _
  rw [ledger_p_app]
  simp [ledgerSplitCoefficients]

/-- Readout before compaction can change, while its total remains fixed. -/
theorem ledgerSplit_step_compact (lam mu : R) (v : Fin 2 → R) (t : R) :
    (ledgerSplitData lam mu).val.step R .compact v t =
      ![v 0 + mu * t, v 1 - mu * t] := by
  change v + (fun k : Fin 2 => (ledgerRawOfCoefficients (ledgerSplitCoefficients lam mu).val).j.app R
    (fun _ => t) ⟨k⟩) = _
  rw [ledger_j_app]
  funext k
  fin_cases k <;> simp [ledgerSplitCoefficients, sub_eq_add_neg]

/-- A raw integer triple whose splitting doubles rather than preserves the input. -/
def ledgerBadIntegerCoefficients : Fin 6 → ℤ := ![1, 1, 1, 1, 0, 0]

/-- The displayed raw tuple fails the exact coefficient conditions. -/
theorem ledgerBadInteger_not_admissible :
    ¬ (ledgerRawOfCoefficients ledgerBadIntegerCoefficients).Admissible := by
  rw [ledger_admissible_iff]
  change ¬ ((1 : ℤ) * 1 + 1 * 1 = 1 ∧ (1 : ℤ) * 0 + 1 * 0 = 0)
  norm_num

/-- Failure is witnessed in the actual native source/target models at the
integer algebra itself; no hypothesis about polynomial generic points is used. -/
theorem ledgerBadInteger_not_native_preserves :
    ¬ PrimitivePreserves CopyingLedgerExamples.interpretation
      ((ledgerRawOfCoefficients ledgerBadIntegerCoefficients).sourceModel ℤ)
      (CopyingLedgerExamples.atomicModel ℤ)
      ((ledgerRawOfCoefficients ledgerBadIntegerCoefficients).nativeMaps ℤ) := by
  rw [LedgerRawData.native_preserves_iff]
  intro h
  have bad := h.1 1
  rw [ledger_i_app, ledger_p_app] at bad
  change (1 : ℤ) * (1 * 1) + 1 * (1 * 1) = 1 at bad
  norm_num at bad

/-- The negative tuple's state map really sends the split input 1 to 2. -/
theorem ledgerBadInteger_split_one :
    (ledgerRawOfCoefficients ledgerBadIntegerCoefficients).read ℤ
      (fun k : Fin 2 => (ledgerRawOfCoefficients ledgerBadIntegerCoefficients).i.app ℤ (fun _ => 1) ⟨k⟩) = 2 := by
  rw [ledger_i_app, ledger_p_app]
  change (1 : ℤ) * (1 * 1) + 1 * (1 * 1) = 2
  norm_num

end SHIGURE.SemanticChanges.CompletionCandidates

namespace SHIGURE.SemanticChanges.CompletionCandidates.GeneralQuadraticExamples

open CategoryTheory PolynomialRealizations MvPolynomial

/-- Use two Boolean labels at one vertex so the inverse relations of this Definition 8.5 example can
test both orders. -/
local instance pairQuiver : Quiver Unit := ⟨fun _ _ => Bool⟩

/-- Two independent generating maps are designated as mutual inverses. -/
def inverseShape : FiniteDiagramPresentation.{0} where
  Vertex := Unit
  quiver := pairQuiver
  vertexFinite := inferInstance
  generatorFinite := by
    change Finite (Σ _ : Unit, Σ _ : Unit, Bool)
    infer_instance
  RelationName := Bool
  relationFinite := inferInstance
  source _ := ()
  target _ := ()
  left
    | false => @Quiver.Path.cons Unit pairQuiver () () ()
        (@Quiver.Path.cons Unit pairQuiver () () () (@Quiver.Path.nil Unit pairQuiver ()) false) true
    | true => @Quiver.Path.cons Unit pairQuiver () () ()
        (@Quiver.Path.cons Unit pairQuiver () () () (@Quiver.Path.nil Unit pairQuiver ()) true) false
  right _ := @Quiver.Path.nil Unit pairQuiver ()

/-- The marked forward generator has its original independent matrix slot. -/
def homEdge : inverseShape.Edge := ⟨(), (), false⟩

/-- The inverse generator is a distinct original matrix slot. -/
def invEdge : inverseShape.Edge := ⟨(), (), true⟩

/-- A concrete general specification with the original nonlinear quantity,
required Law, closed fixed data, marked inverse pair and nonempty extra locus. -/
def quadraticSpec : PolynomialDiagramSpec ℤ where
  shape := inverseShape
  signature _ := ActualModelExamples.signature
  sortFinite _ := by
    let f : ActualModelExamples.SortName → Fin 3 := fun s => match s with
      | .state => 0 | .parameter => 1 | .value => 2
    apply Finite.of_injective f
    intro a b h
    cases a <;> cases b <;> simp_all [f, Fin.ext_iff]
  totalFinite _ := by
    let f : ActualModelExamples.Total → Fin 3 := fun s => match s with
      | .mix => 0 | .zero => 1 | .observe => 2
    apply Finite.of_injective f
    intro a b h
    cases a <;> cases b <;> simp_all [f, Fin.ext_iff]
  quantityFinite _ := inferInstanceAs (Finite Unit)
  relationEmpty _ := inferInstance
  partialEmpty _ := inferInstance
  LawName _ := Unit
  lawFinite _ := inferInstance
  equation _ := BoundedPrimitiveBasicExamples.validEquations
  rank _ _ := 1
  degree _ := BoundedPrimitiveBasicExamples.quadraticBounds
  interpretation _ := Interpretation.identity ActualModelExamples.theory
  relationTyping r := by
    cases r <;> simp only [inverseShape]
    all_goals
      dsimp only [diagramPathInterpretation]
      exact (Interpretation.id_comp
        ((Interpretation.identity ActualModelExamples.theory).comp
          (Interpretation.identity ActualModelExamples.theory))).trans
            (Interpretation.comp_id (Interpretation.identity ActualModelExamples.theory))
  sharedSorts _ := MovingPrimitiveBasicExamples.fixedData.fixedSorts
  sharedRanks _ _ _ := rfl
  FixedBlock := Unit
  fixedBlockFinite := inferInstance
  fixedVertex _ := ()
  fixedSignature _ := MovingPrimitiveBasicExamples.fixedSignature
  fixedNames _ := MovingPrimitiveBasicExamples.fixedNames
  fixedRank _ _ := 1
  fixedRanks _ _ := rfl
  fixedData _ := MovingPrimitiveBasicExamples.fixedNatural
  InverseName := Unit
  inverseFinite := inferInstance
  inverseMark _ := {
    source := ()
    target := ()
    hom := false
    inv := true
    hom_inv := @FiniteDiagramPresentation.NamedRelation.named inverseShape false
    inv_hom := @FiniteDiagramPresentation.NamedRelation.named inverseShape true }
  Parameter := Unit
  parameterFinite := inferInstance
  parameterVertex _ := ()
  parameterSort _ := ActualModelExamples.SortName.state
  EquationName := Unit
  equationFinite := inferInstance
  UnitName := Unit
  unitFinite := inferInstance
  extraEquation _ := X (.inr (.inr ⟨(), 0⟩)) - 1
  unitValue _ := X (.inr (.inr ⟨(), 0⟩))

/-- The models and state maps are supplied independently before any generic
candidate or chart point is extracted. -/
def quadraticNaturalData : NaturalDiagramData quadraticSpec ℤ where
  models _ := ActualModelExamples.model
  bounds _ := BoundedPrimitiveBasicExamples.natural_hasQuadraticBounds
  edge _ := LinearPrimitiveBasicExamples.identityChange
  shared _ := by
    intro S inst alg s hs x j
    rfl
  parameters _ _ := 1

/-- The general semantic object uses the original nontrivial quantity Law and
all its native primitive maps, with every extra condition genuinely populated. -/
def quadraticSemantic : SemanticDiagram quadraticSpec ℤ where
  toNaturalDiagramData := quadraticNaturalData
  relations r S _ _ s x j := by
    cases r <;> simp only [NaturalDiagramData.pathFamily, quadraticNaturalData,
      quadraticSpec, inverseShape]
    all_goals
      dsimp only [diagramPathFamily]
      simp only [cast_eq, LinearPrimitiveBasicExamples.identityChange,
        Fin.cast_eq_self]
      rfl
  fixed f S _ _ := by
    change MovingPrimitiveBasicExamples.fixedNames.val.restrict
      (ActualModelExamples.natural.toStructure S) =
        (MovingPrimitiveBasicExamples.fixedNatural.baseChange (algebraMap ℤ ℤ)).toStructure S
    rw [Algebra.algebraMap_self, NaturalStructure.baseChange_id]
    exact (fixedPolynomialReduct_iff_actual_reduct
      MovingPrimitiveBasicExamples.fixedData.sourceNames.val
      MovingPrimitiveBasicExamples.fixedData.sourceRanks ActualModelExamples.natural
      MovingPrimitiveBasicExamples.fixedData.data).1 MovingPrimitiveBasicExamples.source_fixed S
  equations i := by
    let c : quadraticSpec.Coordinate := .inr (.inr ⟨(), (0 : Fin 1)⟩)
    have polynomial : quadraticSpec.extraEquation i =
        (X c : MvPolynomial quadraticSpec.Coordinate ℤ) -
          (1 : MvPolynomial quadraticSpec.Coordinate ℤ) := rfl
    rw [polynomial, map_sub, aeval_X, map_one]
    change (1 : ℤ) - 1 = 0
    exact sub_self _
  units i := by
    change IsUnit (aeval quadraticNaturalData.coordinates
      (X (.inr (.inr ⟨(), (0 : Fin 1)⟩)) : MvPolynomial quadraticSpec.Coordinate ℤ))
    rw [aeval_X]
    change IsUnit (1 : ℤ)
    exact isUnit_one

/-- The full general inverse extracts the candidate of that independent model. -/
def quadraticCandidate : CandidateDiagram quadraticSpec ℤ := quadraticSemantic.toCandidate

/-- The same actual candidate gives a point of the general finite chart. -/
def quadraticChartPoint : quadraticSpec.chart.Point (R := ℤ) :=
  quadraticSpec.chartPointCandidateEquiv.symm quadraticCandidate

/-- Candidate recovery includes every primitive, inverse map and parameter entry. -/
theorem chartPoint_recovers_candidate :
    quadraticSpec.chartPointCandidateEquiv quadraticChartPoint = quadraticCandidate :=
  quadraticSpec.chartPointCandidateEquiv.apply_symm_apply _

/-- The converse recovers the whole original point, not only a model readout. -/
theorem candidate_recovers_chartPoint :
    quadraticSpec.chartPointCandidateEquiv.symm
      (quadraticSpec.chartPointCandidateEquiv quadraticChartPoint) = quadraticChartPoint :=
  quadraticSpec.chartPointCandidateEquiv.symm_apply_apply _

/-- Generic candidate evaluation recovers the independently supplied semantic object. -/
theorem candidate_recovers_semantic :
    candidateDiagramObjectEquiv quadraticSpec quadraticCandidate = quadraticSemantic :=
  SemanticDiagram.toCandidate_toSemantic quadraticSemantic

/-- A homomorphism from the actual general coordinate algebra represents this model. -/
def quadraticRingPoint : quadraticSpec.chart.CoordinateRing →ₐ[ℤ] ℤ :=
  quadraticSpec.ringPointSemanticEquiv.symm quadraticSemantic

/-- The full coordinate-algebra point evaluates to the original semantic object. -/
theorem ringPoint_recovers_semantic :
    quadraticSpec.ringPointSemanticEquiv quadraticRingPoint = quadraticSemantic :=
  quadraticSpec.ringPointSemanticEquiv.apply_symm_apply _

/-- The inverse also retains the complete original coordinate-algebra homomorphism. -/
theorem semantic_recovers_ringPoint :
    quadraticSpec.ringPointSemanticEquiv.symm
      (quadraticSpec.ringPointSemanticEquiv quadraticRingPoint) = quadraticRingPoint :=
  quadraticSpec.ringPointSemanticEquiv.symm_apply_apply _

/-- After the generic chart round trip the actual quantity remains x² on every algebra. -/
theorem ringPoint_quantity (S : Type) [CommRing S] [Algebra ℤ S] (x : S) :
    (((quadraticSpec.ringPointSemanticEquiv quadraticRingPoint).models ()).evaluate S).obj.quantity ()
      (Assignment.cons (fun _ => x) Assignment.empty) (0 : Fin 1) = x ^ 2 := by
  rw [ringPoint_recovers_semantic]
  rfl

/-- The original parameterized state operation survives the same full round trip. -/
theorem ringPoint_mix (S : Type) [CommRing S] [Algebra ℤ S] (x p : S) :
    (((quadraticSpec.ringPointSemanticEquiv quadraticRingPoint).models ()).evaluate S).obj.total
      ActualModelExamples.Total.mix
      (Assignment.cons (fun _ => x) (Assignment.cons (fun _ => p) Assignment.empty))
      (0 : Fin 1) = x ^ 2 + p := by
  rw [ringPoint_recovers_semantic]
  rfl

/-- The nonempty unit condition reconstructs its original inverse entry. -/
theorem quadraticCandidate_unitInverse : quadraticCandidate.unitInverse () = 1 := by
  have h := quadraticCandidate.unitEquation ()
  change quadraticCandidate.unitInverse () * aeval quadraticCandidate.data.coordinates
    (X (.inr (.inr ⟨(), (0 : Fin 1)⟩)) : MvPolynomial quadraticSpec.Coordinate ℤ) = 1 at h
  rw [aeval_X] at h
  change quadraticCandidate.unitInverse () * 1 = 1 at h
  simpa only [mul_one] using h

/-- Only the forward state component doubles; all original vertex coefficients,
fixed carrier maps and retained parameters remain independently supplied. -/
def badRaw : quadraticSpec.RawData ℤ := by
  classical
  exact {
    coefficients := fun _ => BoundedPrimitiveBasicExamples.quadraticCoefficients
    matrices := fun e => if e.2.2 = true then LinearPrimitiveBasicExamples.identityChange.val.matrices
      else UniversalLinearMatrixBasicExamples.stateDoublingFamily.matrices
    parameters := fun _ _ => 1 }

/-- Bounded coefficient recovery retains the original nonlinear vertex structure in the
doubling counterexample. -/
private theorem badRaw_vertex (v : quadraticSpec.shape.Vertex) :
    badRaw.vertex v = ActualModelExamples.natural :=
  BoundedPrimitiveBasicExamples.quadraticCoefficients_recovers

/-- The general coefficient candidate type rejects the actual state-doubling
map by the original nonlinear quantity equation, not by a replacement Law. -/
theorem badRaw_not_candidate : ¬ ∃ c : CandidateDiagram quadraticSpec ℤ, c.data = badRaw := by
  rintro ⟨c, same⟩
  have models (v : quadraticSpec.shape.Vertex) : c.model v = ActualModelExamples.model := by
    apply Subtype.ext
    change c.data.vertex v = ActualModelExamples.natural
    exact (congrArg (fun x : quadraticSpec.RawData ℤ => x.vertex v) same).trans (badRaw_vertex v)
  have family : (c.change homEdge).val = UniversalLinearMatrixBasicExamples.stateDoublingFamily := by
    change (c.data.matrices homEdge).toNatural = _
    have h := congrArg (fun x : quadraticSpec.RawData ℤ => (x.matrices homEdge).toNatural) same
    apply h.trans
    dsimp only [badRaw, homEdge]
    rw [if_neg (by decide : (false : Bool) ≠ true)]
    exact UniversalLinearMatrixBasicExamples.stateDoublingFamily.toNatural_matrices
  have preserving := Eq.mp (congrArg (fun H : NaturalLinearStateFamily ℤ
    (Interpretation.identity ActualModelExamples.theory).onSort (fun _ => 1) (fun _ => 1) =>
      LinearPreservesAll (Interpretation.identity ActualModelExamples.theory)
        (c.model homEdge.1) (c.model homEdge.2.1) H) family) (c.change homEdge).property
  have endpoints := congrArg₂ (fun A B : NaturalModel ℤ ActualModelExamples.theory (fun _ => 1) =>
    LinearPreservesAll (Interpretation.identity ActualModelExamples.theory) A B
      UniversalLinearMatrixBasicExamples.stateDoublingFamily)
    (models homEdge.1) (models homEdge.2.1)
  exact UniversalLinearMatrixBasicExamples.stateDoubling_not_preserves (Eq.mp endpoints preserving)

end SHIGURE.SemanticChanges.CompletionCandidates.GeneralQuadraticExamples
