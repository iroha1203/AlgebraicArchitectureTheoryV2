import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeSource

/-! # A degree-bounded map can fail its declared native type

The original unary operation has one rank-one input, one rank-one output, and
polynomial degree bound two. Its native declaration adds the independent
linearity test. The two candidates are tested by the same generated rows.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.NativeTypingExamples

open MvPolynomial NativeTyping PolynomialDiagramSchema
open scoped BigOperators

private abbrev D : DiagramSignature where
  carrierCount := 1
  rank _ := 1
  primitiveCount := 1
  arity _ := 1
  input _ _ := 0
  output _ := 0
  degree _ := 2
  fixedSort _ := False
  fixedPrimitive _ := False
  fixedPrimitive_input _ h := h.elim
  fixedPrimitive_output _ h := h.elim
  edgeCount := 0
  source := Fin.elim0
  target := Fin.elim0
  fixedCount := 0
  fixedCarrier := Fin.elim0
  parameterCount := 0

private abbrev c := RingHom.id ℤ
private abbrev kind : Fin D.primitiveCount → Bool := fun _ => false

private abbrev profile : Profile D kind := fun _ => .native (fun h => Bool.false_ne_true h)

private abbrev source : NativeTyping.Source D ℤ kind 0 := ⟨profile, 0, Fin.elim0, Fin.elim0⟩

private def nativePrimitive : Fin profile.signature.primitiveCount :=
  Finite.equivFin profile.Named ⟨(0 : Fin 1), rfl⟩

private def datum (d : ℕ) : SyntaxData D ℤ where
  primitive _ _ := X ⟨(0 : Fin 1), (0 : Fin 1)⟩ ^ d
  edge i := i.elim0
  frame i := i.elim0
  frameInverse i := i.elim0
  parameter := Fin.elim0

private abbrev presentation : Presentation D ℤ := (rawPresentation D ℤ).appendEquations source.equation

private theorem datum_degree (d : ℕ) (bound : d ≤ 2) : (datum d).DegreeBounded := by
  intro f j ν hν
  apply coeff_eq_zero_of_totalDegree_lt
  change (X (⟨(0 : Fin 1), (0 : Fin 1)⟩ : D.InputCoordinate f) ^ d : MvPolynomial _ ℤ).totalDegree <
    ν.sum (fun _ n => n)
  rw [totalDegree_X_pow]
  exact lt_of_le_of_lt bound hν

private theorem raw_admissible (d : ℕ) (bound : d ≤ 2) :
    SemanticAdmissible (rawPresentation D ℤ) c (datum d).evaluate := by
  refine ⟨?_, fun _ _ _ i => i.elim0, fun _ _ _ i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  rw [coefficients_evaluate]
  exact datum_degree d bound

private theorem operation_power (d : ℕ) (f : Fin profile.signature.primitiveCount)
    {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → Fin 1 → T) (j : Fin 1) :
    operation (profile.restrict (datum d).evaluate) f x j = x 0 0 ^ d := by
  let y (z : D.InputCoordinate (profile.original f)) := x z.1 z.2
  change aeval y (X ⟨(0 : Fin 1), (0 : Fin 1)⟩ ^ d) = x 0 0 ^ d
  rw [map_pow, aeval_X]

/-- The unary coordinate map has its original native type over every test algebra. -/
theorem linear_is_multilinear (f : Fin profile.signature.primitiveCount) :
    Multilinear (profile.restrict (datum 1).evaluate) f := by
  intro T _ _
  refine ⟨(MultilinearMap.mkPiRing T (Fin 1) (fun _ : Fin 1 => (1 : T))).compLinearMap
    (fun _ => LinearMap.proj (0 : Fin 1)), ?_⟩
  intro x
  funext j
  change (∏ i : Fin 1, x i (0 : Fin 1)) * 1 =
    operation (profile.restrict (datum 1).evaluate) f x j
  rw [Fin.prod_univ_one, mul_one, operation_power, pow_one]

/-- On the integer test algebra, scaling input one by two gives output four
for the square. A map of the declared unary native type would give two. -/
theorem square_is_not_multilinear : ¬ Multilinear (profile.restrict (datum 2).evaluate) nativePrimitive := by
  intro h
  obtain ⟨F, hF⟩ := h ℤ
  let inputOne : Fin 1 → Fin 1 → ℤ := fun _ _ => 1
  let inputTwo : Fin 1 → Fin 1 → ℤ := fun _ _ => 2
  have scaled : (fun i : Fin 1 => (2 : ℤ) • inputOne i) = inputTwo := by
    funext i j
    simp only [inputOne, inputTwo, Pi.smul_apply, smul_eq_mul, mul_one]
  have productTwo : (∏ _ : Fin (profile.signature.arity nativePrimitive), (2 : ℤ)) = 2 :=
    Fin.prod_univ_one (fun _ : Fin 1 => (2 : ℤ))
  have scaledOutput : F inputTwo = (2 : ℤ) • F inputOne :=
    (congrArg (fun y : Fin 1 → Fin 1 → ℤ => F y) scaled).symm.trans
      ((F.map_smul_univ (fun _ => (2 : ℤ)) inputOne).trans
        (congrArg (fun n : ℤ => n • F inputOne) productTwo))
  have hscale := (hF inputTwo).symm.trans (scaledOutput.trans
    (congrArg (fun y : Fin 1 → ℤ => (2 : ℤ) • y) (hF inputOne)))
  have atCoordinate := congrFun hscale (0 : Fin 1)
  have equation : operation (profile.restrict (datum 2).evaluate) nativePrimitive inputTwo (0 : Fin 1) =
      2 * operation (profile.restrict (datum 2).evaluate) nativePrimitive inputOne (0 : Fin 1) := by
    simpa only [Pi.smul_apply, smul_eq_mul] using atCoordinate
  rw [operation_power, operation_power] at equation
  exact (by decide : (2 : ℤ) ^ 2 ≠ 2 * 1 ^ 2) equation

/-- The actual scalar row for the declared operation rejects the square candidate. -/
theorem square_fails_native_row :
    ¬ (source.equation (.inl ⟨nativePrimitive, (0 : Fin 1)⟩)).Holds c (datum 2).evaluate := by
  intro h
  apply square_is_not_multilinear
  apply (rows_iff (profile.restrict (datum 2).evaluate) c nativePrimitive).mp
  intro j
  change Fin 1 at j
  have same : j = (0 : Fin 1) := Subsingleton.elim j 0
  subst j
  exact (profile.includeEquation_iff (row nativePrimitive (0 : Fin 1)) c (datum 2).evaluate).mp h

/-- Both candidates satisfy the degree bound. The common generated presentation
accepts the linear candidate and rejects the square by its native typing row. -/
theorem linear_accepted_square_rejected :
    (datum 1).DegreeBounded ∧ (datum 2).DegreeBounded ∧
    SemanticAdmissible presentation c (datum 1).evaluate ∧
    ¬ SemanticAdmissible presentation c (datum 2).evaluate := by
  have linearHolds : source.Holds c (datum 1).evaluate :=
    ⟨linear_is_multilinear, fun i => i.elim0⟩
  refine ⟨datum_degree 1 (by decide), datum_degree 2 (by decide), ?_, ?_⟩
  · exact ((rawPresentation D ℤ).semanticAdmissible_append_iff source.equation c _).mpr
      ⟨raw_admissible 1 (by decide), (source.equations_iff c _).mpr linearHolds⟩
  · intro h
    have rows := (((rawPresentation D ℤ).semanticAdmissible_append_iff source.equation c _).mp h).2
    exact square_fails_native_row (rows (.inl ⟨nativePrimitive, (0 : Fin 1)⟩))

end SHIGURE.ConstrainedChanges.PolynomialCandidates.NativeTypingExamples
