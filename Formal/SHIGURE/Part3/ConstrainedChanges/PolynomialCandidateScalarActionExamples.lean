import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexEvaluation

/-! # A shared scalar acts on a moving sort in an original generator square

The loop fixes the shared rank-one sort and has a moving rank-one state
component. The original binary operation is translated to scalar action
on its transported inputs. No multiplication or scalar-action primitive
is added to the target signature.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.ScalarActionExamples

open MvPolynomial WrittenDiagram VertexSignatures PolynomialRules
open SHIGURE.SemanticChanges

private def owner (s : Fin 2) : Ownership (Fin 1) :=
  if s = 0 then .shared (fun _ => True) ⟨0, trivial⟩ else .privateAt 0

private abbrev V : VertexSignatures where
  vertexCount := 1
  carrierCount := 2
  sortOwner := owner
  rank _ := 1
  primitiveCount := 1
  primitiveOwner _ := .privateAt 0
  arity _ := 2
  input _ i := i
  output _ := 1
  degree _ := 2
  kind _ := false
  inputAt v p h i := by
    change v = 0 at h
    subst v
    fin_cases i <;> simp [owner, Ownership.At]
  outputAt v p h := by
    change v = 0 at h
    subst v
    simp [owner, Ownership.At]
  sharedInput _ h := h.elim
  sharedOutput _ h := h.elim
  generatorCount := 1
  source _ := 0
  target _ := 0
  onSort _ s := s
  onShared _ _ _ := rfl
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 0

private def translation (i : V.PreservationIndex) : V.Target ℤ i :=
  .smulScalar
    (.coordinate (V.onSort i.1 (V.sourceInput i (0 : Fin 2))) (by
      change (owner (0 : Fin 2)).Shared
      simp [owner, Ownership.Shared]) (.var (0 : Fin 2)) (0 : Fin 1))
    (.var (1 : Fin 2))

private abbrev L : V.Declarations ℤ where
  translation i := .written (translation i)
  strict f := f.property.elim
  referenceValue i := i.1.property.elim
  referenceArrow i := i.1.property.elim
  vectorLawCount := 0
  vectorLaw := Fin.elim0
  scalarLawCount := 0
  scalarLaw := Fin.elim0
  relationCount := 0
  relation := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0

private abbrev c := RingHom.id ℤ

private def inputCoordinate (p : Fin V.primitiveCount) (i : Fin 2) :
    V.signature.InputCoordinate p :=
  ⟨i, (0 : Fin 1)⟩

private def record (n : ℤ) : SyntaxData V.signature ℤ where
  primitive p _ := C n * (X (inputCoordinate p 0) * X (inputCoordinate p 1))
  edge _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  frame _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  frameInverse _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  parameter := Fin.elim0

private theorem degreeBounded (n : ℤ) : (record n).DegreeBounded := by
  intro p j ν h
  apply coeff_eq_zero_of_totalDegree_lt
  refine lt_of_le_of_lt ?_ h
  change (C n * (X (inputCoordinate p 0) * X (inputCoordinate p 1))).totalDegree ≤ 2
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_X]

private theorem id_run {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) :
    (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run x = x := by
  change ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (algebraMap ℤ T)).mulVec x = x
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

private theorem component_run (n : ℤ) (g : Fin V.generatorCount) (s : V.SortAt (V.source g))
    {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) :
    ((V.component g s).natural (record n).evaluate).run x = x := by
  funext j
  rw [ComponentAt.natural, retypeLinear_apply]
  change (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run x j = x j
  exact congrFun (id_run x) j

private theorem source_value (n : ℤ) (i : V.PreservationIndex) {T : Type}
    [CommRing T] [Algebra ℤ T] (x : V.signature.InputCoordinate i.2.val → T) (j : Fin 1) :
    ((V.component i.1 (V.sourceOutput i)).natural (record n).evaluate).run
        (fun l => ((record n).evaluate.primitive i.2.val l).run x) j =
      algebraMap ℤ T n * (x (inputCoordinate i.2.val 0) * x (inputCoordinate i.2.val 1)) := by
  rw [component_run]
  change aeval x (C n * (X (inputCoordinate i.2.val 0) * X (inputCoordinate i.2.val 1))) = _
  simp only [map_mul, aeval_C, aeval_X, inputCoordinate]

private theorem target_value (n : ℤ) (i : V.PreservationIndex) {T : Type}
    [CommRing T] [Algebra ℤ T] (x : V.signature.InputCoordinate i.2.val → T) (j : Fin 1) :
    (translation i).value c (record n).evaluate
        (fun a => ((V.component i.1 (V.sourceInput i a)).natural (record n).evaluate).run
          (fun z => x ⟨a, z⟩)) j =
      x (inputCoordinate i.2.val 0) * x (inputCoordinate i.2.val 1) := by
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  change ((V.component i.1 (V.sourceInput i (0 : Fin 2))).natural (record n).evaluate).run
      (fun z => x ⟨(0 : Fin 2), z⟩) (0 : Fin 1) *
    ((V.component i.1 (V.sourceInput i (1 : Fin 2))).natural (record n).evaluate).run
      (fun z => x ⟨(1 : Fin 2), z⟩) (0 : Fin 1) = _
  have left := congrFun
    (component_run n i.1 (V.sourceInput i (0 : Fin 2)) (fun z => x ⟨(0 : Fin 2), z⟩)) (0 : Fin 1)
  have right := congrFun
    (component_run n i.1 (V.sourceInput i (1 : Fin 2)) (fun z => x ⟨(1 : Fin 2), z⟩)) (0 : Fin 1)
  exact congrArg₂ (· * ·) left right

/-- The original moving-state square with a shared input holds exactly for scalar action. -/
theorem square_iff (n : ℤ) (i : V.PreservationIndex) :
    V.TargetSquare i (L.translation i) c (record n).evaluate ↔ n = 1 := by
  constructor
  · intro h
    let x : V.signature.InputCoordinate i.2.val → ℤ := fun _ => 1
    have h0 := congrFun (h ℤ x) (0 : Fin 1)
    have e := (source_value n i x 0).symm.trans (h0.trans (target_value n i x 0))
    simpa only [x, Algebra.algebraMap_self_apply, mul_one] using e
  · rintro rfl T _ _ x
    funext j
    exact (source_value 1 i x j).trans (by
      rw [map_one, one_mul]
      exact (target_value 1 i x j).symm)

private def noFrame (a : Fin V.signature.fixedCount) : False :=
  ((Finite.equivFin V.FrameIndex).symm a).1.property

/-- The whole canonical presentation accepts the intended scalar action and rejects the doubled action. -/
theorem accepted_iff (n : ℤ) : SemanticAdmissible L.presentation c (record n).evaluate ↔ n = 1 := by
  constructor
  · intro h
    let i : V.PreservationIndex := ⟨0, ⟨0, rfl⟩⟩
    exact (square_iff n i).mp (((L.semantic_iff c _).mp h).1.preservation i)
  · rintro rfl
    apply (L.semantic_iff c _).mpr
    refine ⟨⟨?_, ⟨fun i => i.elim0, fun i => i.1.elim0⟩, fun i => (square_iff 1 i).mpr rfl,
      fun i => i.property.elim, fun _ _ _ a => (noFrame a).elim, fun i => i.1.property.elim,
      ⟨fun i => i.1.property.elim, ?_, fun i => (noFrame i.val).elim⟩,
      fun i => i.elim0, NativeTyping.Source.empty_holds c _, fun i => i.elim0,
      ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.2.val.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
    · rw [coefficients_evaluate]
      exact degreeBounded 1
    · intro i T _ _ x j
      change (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run x j = x j
      exact congrFun (id_run x) j

private def operands (n : ℤ) :
    ∀ i, Value L.presentation c (inputKind (.assemble : Symbol V.signature) i)
  | none => ⟨⟨(record n).edge, (record n).frame, (record n).frameInverse, (record n).parameter⟩⟩
  | some i => ⟨(record n).primitive i.1 i.2⟩

/-- The actual RuleData assembly domain uses the extended translation residual. -/
theorem actual_assembly_iff (n : ℤ) :
    (⟨Fin.elim0⟩, number (.assemble : Symbol V.signature) (Value L.presentation c) (operands n)) ∈
      (data L.presentation c).domain .assemble ↔ n = 1 := by
  change Domain L.presentation c .assemble ⟨Fin.elim0⟩
    ((number (.assemble : Symbol V.signature) (Value L.presentation c)).symm
      ((number (.assemble : Symbol V.signature) (Value L.presentation c)) (operands n))) ↔ _
  rw [Equiv.symm_apply_apply]
  change SyntaxAdmissible L.presentation c (record n) Fin.elim0 ↔ _
  constructor
  · intro h
    exact (accepted_iff n).mp (evaluate_admissible L.presentation c ⟨record n, Fin.elim0, h⟩)
  · intro h
    exact (L.syntax_iff c (record n) Fin.elim0).mpr
      ⟨(L.semantic_iff c _).mp ((accepted_iff n).mpr h), fun i => i.elim0⟩

/-- A closed expression of the original rule system evaluates to true scalar action. -/
theorem scalar_action_rule_candidate :
    ∃ e : RuleCandidate (data L.presentation c) (shape V.signature).outputType,
      e.eval.val = (record 1).evaluate := by
  let A : SemanticObject L.presentation c := ⟨(record 1).evaluate, (accepted_iff 1).mpr rfl⟩
  obtain ⟨e, he⟩ := exists_ruleCandidate L.presentation c A
  exact ⟨e, congrArg Subtype.val he⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.ScalarActionExamples
