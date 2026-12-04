import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexEvaluation

/-! # Nested fixed values in original vertex Laws

The only declared primitive is a unary square candidate `b`. Both `b(1) = 1`
and `b(x * x) = b(x) * b(x)` use the original shared scalar sort and primitive.
The coefficient of the square is left free in the input array, and the
generated assembly guard detects when either equation fails.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.LocalPolynomialLawExamples

open MvPolynomial WrittenDiagram VertexSignatures PolynomialRules

private abbrev V : VertexSignatures where
  vertexCount := 1
  carrierCount := 1
  sortOwner _ := .shared (fun _ => True) ⟨0, trivial⟩
  rank _ := 1
  primitiveCount := 1
  primitiveOwner _ := .privateAt 0
  arity _ := 1
  input _ _ := 0
  output _ := 0
  degree _ := 2
  kind _ := false
  inputAt _ _ _ _ := trivial
  outputAt _ _ _ := trivial
  sharedInput _ h := h.elim
  sharedOutput _ h := h.elim
  generatorCount := 0
  source := Fin.elim0
  target := Fin.elim0
  onSort g := g.elim0
  onShared g := g.elim0
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 0

private abbrev scalarSort : V.SortAt 0 := ⟨0, trivial⟩
private abbrev c := RingHom.id ℤ

private def b {q : ℕ} {Γ : Fin q → V.SortAt 0} (t : V.TargetTerm 0 ℤ Γ scalarSort) :
    V.TargetTerm 0 ℤ Γ scalarSort :=
  .primitive (⟨0, rfl⟩ : V.PrimitiveAt 0) (fun _ => t)

private def fixedValue {q : ℕ} {Γ : Fin q → V.SortAt 0} (a : V.TargetScalar 0 ℤ Γ) :
    V.TargetTerm 0 ℤ Γ scalarSort :=
  .fixed scalarSort trivial (fun _ => a)

private def readValue {q : ℕ} {Γ : Fin q → V.SortAt 0} (t : V.TargetTerm 0 ℤ Γ scalarSort) :
    V.TargetScalar 0 ℤ Γ :=
  .coordinateAt scalarSort (V.shared_is_fixed scalarSort.val trivial) t 0

private abbrev unitLaw : V.LocalVectorLaw ℤ where
  vertex := 0
  inputCount := 0
  input := Fin.elim0
  output := scalarSort
  lhs := b (fixedValue (.scalar 1))
  rhs := fixedValue (.scalar 1)

private def squareInput : V.TargetTerm 0 ℤ (fun _ : Fin 1 => scalarSort) scalarSort :=
  .fixedAt scalarSort (V.shared_is_fixed scalarSort.val trivial)
    (fun _ => .mul (readValue (.var 0)) (readValue (.var 0)))

private abbrev productLaw : V.LocalScalarLaw ℤ where
  vertex := 0
  inputCount := 1
  input _ := scalarSort
  lhs := readValue (b squareInput)
  rhs := .mul (readValue (b (.var 0))) (readValue (b (.var 0)))

private abbrev L : V.Declarations ℤ where
  translation i := i.1.elim0
  strict i := i.property.elim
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
  localVectorLawCount := 1
  localVectorLaw _ := unitLaw
  localScalarLawCount := 1
  localScalarLaw _ := productLaw

private def inputCoordinate (p : Fin V.primitiveCount) : V.signature.InputCoordinate p :=
  ⟨(0 : Fin 1), (0 : Fin 1)⟩

private def record (n : ℤ) : SyntaxData V.signature ℤ where
  primitive p _ := C n * (X (inputCoordinate p) * X (inputCoordinate p))
  edge _ := 0
  frame _ := 1
  frameInverse _ := 1
  parameter := Fin.elim0

private theorem degreeBounded (n : ℤ) : (record n).DegreeBounded := by
  intro p j ν h
  apply coeff_eq_zero_of_totalDegree_lt
  refine lt_of_le_of_lt ?_ h
  change (C n * (X (inputCoordinate p) * X (inputCoordinate p))).totalDegree ≤ 2
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_X]

private theorem b_value {q : ℕ} {Γ : Fin q → V.SortAt 0}
    {T : Type} [CommRing T] [Algebra ℤ T] (n : ℤ) (x : Fin q → Fin 1 → T)
    (t : V.TargetTerm 0 ℤ Γ scalarSort) (j : Fin 1) :
    (b t).value c (record n).evaluate x j =
      algebraMap ℤ T n * (t.value c (record n).evaluate x 0 * t.value c (record n).evaluate x 0) := by
  change aeval (fun z : V.signature.InputCoordinate (0 : Fin 1) =>
    t.value c (record n).evaluate x z.2)
    (C n * (X (inputCoordinate 0) * X (inputCoordinate 0))) = _
  simp only [map_mul, aeval_C, aeval_X, inputCoordinate]

private theorem unit_value {T : Type} [CommRing T] [Algebra ℤ T] (n : ℤ)
    (x : ∀ i, Fin (V.rank (unitLaw.input i).val) → T) (j : Fin 1) :
    unitLaw.lhs.value c (record n).evaluate x j = algebraMap ℤ T n := by
  change (b (fixedValue (.scalar 1))).value c (record n).evaluate x j = _
  rw [b_value]
  change algebraMap ℤ T n * (algebraMap ℤ T 1 * algebraMap ℤ T 1) = _
  simp only [map_one, mul_one]

/-- The closed equation distinguishes the normalized square from every other coefficient. -/
theorem unit_law_iff (n : ℤ) : unitLaw.Holds c (record n).evaluate ↔ n = 1 := by
  constructor
  · intro h
    let x : ∀ i, Fin (V.rank (unitLaw.input i).val) → ℤ := fun i => i.elim0
    have e := (unit_value n x 0).symm.trans (congrFun (h ℤ x) (0 : Fin 1))
    change algebraMap ℤ ℤ n = algebraMap ℤ ℤ 1 at e
    simpa only [Algebra.algebraMap_self_apply] using e
  · rintro rfl T _ _ x
    funext j
    exact unit_value 1 x j

private theorem product_value {T : Type} [CommRing T] [Algebra ℤ T] (n : ℤ)
    (x : ∀ i, Fin (V.rank (productLaw.input i).val) → T) :
    let z := x 0 0
    productLaw.lhs.value c (record n).evaluate x =
      algebraMap ℤ T n * ((z * z) * (z * z)) ∧
    productLaw.rhs.value c (record n).evaluate x =
      (algebraMap ℤ T n * (z * z)) * (algebraMap ℤ T n * (z * z)) := by
  constructor
  · change (b squareInput).value c (record n).evaluate x 0 = _
    exact b_value n x squareInput 0
  · change (b (.var 0)).value c (record n).evaluate x 0 *
      (b (.var 0)).value c (record n).evaluate x 0 = _
    rw [b_value]
    rfl

private theorem product_one : productLaw.Holds c (record 1).evaluate := by
  intro T _ _ x
  obtain ⟨hl, hr⟩ := product_value 1 x
  simp only [hl, hr, map_one, one_mul]

/-- The second Law is independently false for the doubled square on input one. -/
theorem doubled_product_rejected : ¬ productLaw.Holds c (record 2).evaluate := by
  intro h
  let x : ∀ i, Fin (V.rank (productLaw.input i).val) → ℤ := fun _ _ => 1
  obtain ⟨hl, hr⟩ := product_value 2 x
  have e := hl.symm.trans ((h ℤ x).trans hr)
  change algebraMap ℤ ℤ 2 * ((1 * 1) * (1 * 1)) =
    (algebraMap ℤ ℤ 2 * (1 * 1)) * (algebraMap ℤ ℤ 2 * (1 * 1)) at e
  rw [Algebra.algebraMap_self_apply] at e
  exact (by decide : ¬ ((2 : ℤ) * ((1 * 1) * (1 * 1)) = (2 * (1 * 1)) * (2 * (1 * 1)))) e

private def noFrame (a : Fin V.signature.fixedCount) : False :=
  ((Finite.equivFin V.FrameIndex).symm a).1.property

/-- Both original Laws contribute structural residuals to one generated presentation. -/
theorem accepted_iff (n : ℤ) : SemanticAdmissible L.presentation c (record n).evaluate ↔ n = 1 := by
  constructor
  · intro h
    exact (unit_law_iff n).mp (((L.semantic_iff c _).mp h).1.localLaws.1 0)
  · rintro rfl
    apply (L.semantic_iff c _).mpr
    refine ⟨⟨?_, ⟨fun i => i.elim0, fun i => i.1.elim0⟩, fun i => i.1.elim0,
      fun i => i.property.elim, fun _ _ _ a => (noFrame a).elim, fun i => i.1.property.elim,
      ⟨fun i => i.1.property.elim, fun i => i.val.1.elim0, fun i => (noFrame i.val).elim⟩,
      fun i => i.elim0, NativeTyping.Source.empty_holds c _, fun i => i.elim0,
      ⟨fun _ => (unit_law_iff 1).mpr rfl, fun _ => product_one⟩, fun i => i.2.val.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
    rw [coefficients_evaluate]
    exact degreeBounded 1

private def operands (n : ℤ) :
    ∀ i, Value L.presentation c (inputKind (.assemble : Symbol V.signature) i)
  | none => ⟨⟨(record n).edge, (record n).frame, (record n).frameInverse, (record n).parameter⟩⟩
  | some i => ⟨(record n).primitive i.1 i.2⟩

/-- The actual assembly rule of Definition 8.1 tests the original vertex Laws. -/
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

/-- The accepted square is realized by a closed expression in the actual rule data. -/
theorem square_rule_candidate :
    ∃ e : RuleCandidate (data L.presentation c) (shape V.signature).outputType,
      e.eval.val = (record 1).evaluate := by
  let A : SemanticObject L.presentation c := ⟨(record 1).evaluate, (accepted_iff 1).mpr rfl⟩
  obtain ⟨e, he⟩ := exists_ruleCandidate L.presentation c A
  exact ⟨e, congrArg Subtype.val he⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.LocalPolynomialLawExamples
