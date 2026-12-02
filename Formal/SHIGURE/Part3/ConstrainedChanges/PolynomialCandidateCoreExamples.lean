import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidates

/-! # Integer witnesses for the polynomial candidate conditions

The diagram has one rank-one carrier, one unary primitive of degree zero,
and one retained integer parameter. A change of sign detects dependence on
a carrier coordinate, while the additional condition on the retained
parameter is invariant under every comparison.
-/

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.CoreExamples

open MvPolynomial

noncomputable section

/-- One unary primitive on a free rank-one carrier, with a retained parameter. -/
private abbrev shape : DiagramSignature where
  carrierCount := 1
  rank _ := 1
  primitiveCount := 1
  arity _ := 1
  input _ _ := 0
  output _ := 0
  degree _ := 0
  fixedSort _ := False
  fixedPrimitive _ := False
  fixedPrimitive_input _ h := h.elim
  fixedPrimitive_output _ h := h.elim
  edgeCount := 0
  source := Fin.elim0
  target := Fin.elim0
  fixedCount := 0
  fixedCarrier := Fin.elim0
  parameterCount := 1

/-- The unique input coordinate of the primitive. -/
private def argument : shape.InputCoordinate 0 := ⟨0, 0⟩

/-- A polynomial operation and the one retained parameter determine the raw record. -/
private def datum (p : MvPolynomial (shape.InputCoordinate 0) ℤ) (n : ℤ) :
    SyntaxData shape ℤ where
  primitive _ _ := p
  edge i := nomatch i
  frame i := nomatch i
  frameInverse i := nomatch i
  parameter _ := n

/-- Constant operations supply the positive instances and the sign comparison. -/
private def constantDatum (a n : ℤ) : SyntaxData shape ℤ := datum (C a) n

/-- One additional equation and one unit condition on this diagram. -/
private abbrev conditions (e g : MvPolynomial shape.Slot ℤ) : Presentation shape ℤ where
  equationCount := 0
  variableCount := Fin.elim0
  left i := nomatch i
  right i := nomatch i
  additionalCount := 1
  additional _ := e
  unitCount := 1
  unitPolynomial _ := g

/-- The retained integer parameter is required to vanish, and the unit is one. -/
private abbrev parameterCondition : Presentation shape ℤ :=
  conditions (X (.parameter 0)) (C 1)

/-- The additional condition reads the retained parameter itself. -/
private theorem parameter_condition_iff (A : SyntaxData shape ℤ) :
    AdditionalAdmissible parameterCondition (RingHom.id ℤ) A ↔ A.parameter 0 = 0 := by
  constructor
  · intro h
    have h₀ := h.1 0
    change eval₂ (RingHom.id ℤ) A.slot (X (.parameter 0)) = 0 at h₀
    simpa only [eval₂_X, SyntaxData.slot] using h₀
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · change eval₂ (RingHom.id ℤ) A.slot (X (.parameter 0)) = 0
      simpa only [eval₂_X, SyntaxData.slot] using h
    · change IsUnit (eval₂ (RingHom.id ℤ) A.slot (C 1))
      simp

/-- Every constant operation meets the exact bound from Definition 8.5. -/
theorem constant_degree_bounded (a n : ℤ) :
    (constantDatum a n).DegreeBounded := by
  classical
  intro f j ν h
  have hn : ν ≠ 0 := by
    intro hh
    subst ν
    change 0 < (0 : shape.InputCoordinate f →₀ ℕ).sum (fun _ n => n) at h
    simp at h
  change coeff ν (C a) = 0
  simp only [coeff_C, if_neg (Ne.symm hn)]

/-- The polynomial variable violates the degree-zero bound at its linear coefficient. -/
theorem variable_not_degree_bounded :
    ¬ (datum (X argument) 0).DegreeBounded := by
  intro h
  have ht : shape.degree 0 < (Finsupp.single argument 1).sum (fun _ i => i) := by
    change 0 < (Finsupp.single argument 1).sum (fun _ i => i)
    simp
  have hc := h 0 0 (Finsupp.single argument 1) ht
  change coeff (Finsupp.single argument 1) (X argument : MvPolynomial (shape.InputCoordinate 0) ℤ) = 0 at hc
  rw [coeff_X] at hc
  exact (one_ne_zero : (1 : ℤ) ≠ 0) hc

/-- A zero retained parameter satisfies the additional equation and the unit test. -/
theorem zero_parameter_additionally_admissible :
    AdditionalAdmissible parameterCondition (RingHom.id ℤ) (constantDatum 1 0) :=
  (parameter_condition_iff _).2 rfl

/-- A nonzero retained parameter violates the same additional equation. -/
theorem one_parameter_not_additionally_admissible :
    ¬ AdditionalAdmissible parameterCondition (RingHom.id ℤ) (constantDatum 1 1) := by
  intro h
  exact (one_ne_zero : (1 : ℤ) ≠ 0) ((parameter_condition_iff _).1 h)

/-- A constant operation with the zero parameter is a lawful coefficient candidate. -/
theorem constant_syntax_admissible :
    SyntaxAdmissible parameterCondition (RingHom.id ℤ) (constantDatum 1 0) (fun _ => 1) := by
  refine ⟨constant_degree_bounded 1 0, ?_, ?_, zero_parameter_additionally_admissible.1, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · intro i
    change (1 : ℤ) * eval₂ (RingHom.id ℤ) (constantDatum 1 0).slot (C 1) = 1
    simp

/-- Keeping the operation and inverse fixed, parameter one fails syntactic admissibility. -/
theorem one_parameter_not_syntax_admissible :
    ¬ SyntaxAdmissible parameterCondition (RingHom.id ℤ) (constantDatum 1 1) (fun _ => 1) := by
  intro h
  have h₀ := h.2.2.2.1 0
  change eval₂ (RingHom.id ℤ) (constantDatum 1 1).slot (X (.parameter 0)) = 0 at h₀
  rw [eval₂_X] at h₀
  exact (one_ne_zero : (1 : ℤ) ≠ 0) h₀

/-- Evaluation of the explicit coefficient candidate gives an independent admissible object. -/
theorem constant_semantic_admissible :
    SemanticAdmissible parameterCondition (RingHom.id ℤ) (constantDatum 1 0).evaluate :=
  evaluate_admissible parameterCondition (RingHom.id ℤ)
    ⟨constantDatum 1 0, fun _ => 1, constant_syntax_admissible⟩

/-- In the independent condition the evaluated operation still fails when the retained value is one. -/
theorem one_parameter_not_semantic_admissible :
    ¬ SemanticAdmissible parameterCondition (RingHom.id ℤ) (constantDatum 1 1).evaluate := by
  intro h
  have h₀ := h.2.2.2.1 0
  change eval₂ (RingHom.id ℤ) (constantDatum 1 1).evaluate.coefficients.slot (X (.parameter 0)) = 0 at h₀
  rw [eval₂_X] at h₀
  exact (one_ne_zero : (1 : ℤ) ≠ 0) h₀

/-- The retained-parameter equation is invariant under the full comparison family. -/
theorem parameter_condition_comparison_invariant :
    AdditionalComparisonInvariant parameterCondition (RingHom.id ℤ) := by
  intro A B _ _ e
  rw [parameter_condition_iff, parameter_condition_iff, e.parameter]

/-- The matrix of multiplication by minus one on the rank-one carrier. -/
private def signMatrix : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => -1

/-- The sign change is its own inverse. -/
private theorem signMatrix_mul_self : signMatrix * signMatrix = 1 := by
  funext i j
  have hij : i = j := Subsingleton.elim _ _
  subst j
  simp only [Matrix.mul_apply, Fin.sum_univ_one, signMatrix, Matrix.one_apply_eq, neg_mul_neg,
    one_mul]

/-- Changing the basis by multiplication by minus one sends a constant to its negative. -/
private def signComparison (a : ℤ) : SyntaxComparison (constantDatum a 0) (constantDatum (-a) 0) where
  matrix _ := signMatrix
  inverse _ := signMatrix
  inverse_left _ := signMatrix_mul_self
  inverse_right _ := signMatrix_mul_self
  primitive f := by
    funext j
    change (∑ _ : Fin 1, (C (-1) * C a : MvPolynomial (shape.InputCoordinate f) ℤ)) = _
    calc
      _ = C (-a) := by rw [Fin.sum_univ_one, ← map_mul, neg_one_mul]
      _ = _ := by simp only [constantDatum, datum, aeval_C, MvPolynomial.algebraMap_eq]
  edge i := nomatch i
  frame i := nomatch i
  fixedSort _ h := h.elim
  parameter := rfl

/-- The sign change is a comparison between the constant one and minus one. -/
theorem sign_syntax_comparison :
    Nonempty (SyntaxComparison (constantDatum 1 0) (constantDatum (-1) 0)) :=
  ⟨signComparison 1⟩

/-- Evaluating the sign change gives a comparison of the corresponding natural operations. -/
theorem sign_semantic_comparison :
    Nonempty (SemanticComparison (constantDatum 1 0).evaluate (constantDatum (-1) 0).evaluate) :=
  ⟨(signComparison 1).evaluate⟩

/-- A linear equivalence sends the zero operation to zero on the coefficient algebra. -/
theorem zero_one_no_semantic_comparison :
    ¬ Nonempty (SemanticComparison (constantDatum 0 0).evaluate (constantDatum 1 0).evaluate) := by
  rintro ⟨f⟩
  have hz : (fun j : Fin 1 =>
      ((constantDatum 0 0).evaluate.primitive 0 j).run (fun _ => (0 : ℤ))) = 0 := by
    funext j
    change aeval (fun _ : shape.InputCoordinate 0 => (0 : ℤ)) (C 0) = 0
    simp
  have h := f.primitive (S := ℤ) 0 (fun _ => 0)
  rw [hz, map_zero] at h
  have h₀ := congrFun h 0
  change (0 : ℤ) = aeval (fun i : shape.InputCoordinate 0 =>
    f.onCarrier (S := ℤ) (shape.input 0 i.1) (fun _ => 0) i.2) (C 1) at h₀
  rw [aeval_C, map_one] at h₀
  exact zero_ne_one h₀

/-- A comparison of the zero and one coefficient records would evaluate to a linear comparison. -/
theorem zero_one_no_syntax_comparison :
    ¬ Nonempty (SyntaxComparison (constantDatum 0 0) (constantDatum 1 0)) := by
  rintro ⟨f⟩
  exact zero_one_no_semantic_comparison ⟨f.evaluate⟩

/-- The degree-zero coefficient of the unique primitive. -/
private def constantSlot : shape.Slot :=
  .coefficient 0 0 ⟨0, by simp⟩

/-- Requiring this basis coordinate to be one gives a basis-dependent condition. -/
private abbrev coordinateCondition : Presentation shape ℤ :=
  conditions (X constantSlot - C 1) (C 1)

/-- The coordinate equation holds exactly when the constant is one. -/
private theorem coordinate_condition_iff (a : ℤ) :
    AdditionalAdmissible coordinateCondition (RingHom.id ℤ) (constantDatum a 0) ↔ a = 1 := by
  have he : eval₂ (RingHom.id ℤ) (constantDatum a 0).slot (X constantSlot - C 1) = a - 1 := by
    have hs : (constantDatum a 0).slot constantSlot = a :=
      coeff_zero_C (σ := shape.InputCoordinate 0) a
    simp only [eval₂_sub, eval₂_X, eval₂_C, RingHom.id_apply, hs]
  constructor
  · intro h
    have h₀ := h.1 0
    change eval₂ (RingHom.id ℤ) (constantDatum a 0).slot (X constantSlot - C 1) = 0 at h₀
    rw [he] at h₀
    exact sub_eq_zero.mp h₀
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · change eval₂ (RingHom.id ℤ) (constantDatum a 0).slot (X constantSlot - C 1) = 0
      rw [he, h, sub_self]
    · change IsUnit (eval₂ (RingHom.id ℤ) (constantDatum a 0).slot (C 1))
      simp

/-- The actual sign comparison sends a satisfying coefficient to a failing one. -/
theorem coordinate_condition_not_comparison_invariant :
    ¬ AdditionalComparisonInvariant coordinateCondition (RingHom.id ℤ) := by
  intro h
  have hs (a : ℤ) :
      SyntaxStructurallyAdmissible coordinateCondition (RingHom.id ℤ) (constantDatum a 0) :=
    ⟨constant_degree_bounded a 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have h₀ := (coordinate_condition_iff 1).2 rfl
  have h₁ := (h _ _ (hs 1) (hs (-1)) (signComparison 1)).1 h₀
  exact (by decide : (-1 : ℤ) ≠ 1) ((coordinate_condition_iff (-1)).1 h₁)

/-- With the additional equation satisfied, making the prescribed unit zero fails the same test. -/
theorem zero_parameter_not_unit :
    ¬ AdditionalAdmissible (conditions (C 0) (X (.parameter 0))) (RingHom.id ℤ) (constantDatum 1 0) := by
  intro h
  have h₀ := h.2 0
  change IsUnit (eval₂ (RingHom.id ℤ) (constantDatum 1 0).slot (X (.parameter 0))) at h₀
  have hz : IsUnit (0 : ℤ) := by
    simpa only [eval₂_X, SyntaxData.slot, constantDatum, datum] using h₀
  exact not_isUnit_zero hz

/-- One rank-one carrier with a fixed frame and no operations, edges, or parameters. -/
private abbrev framedShape : DiagramSignature where
  carrierCount := 1
  rank _ := 1
  primitiveCount := 0
  arity := Fin.elim0
  input i := nomatch i
  output := Fin.elim0
  degree := Fin.elim0
  fixedSort _ := False
  fixedPrimitive := Fin.elim0
  fixedPrimitive_input i := nomatch i
  fixedPrimitive_output i := nomatch i
  edgeCount := 0
  source := Fin.elim0
  target := Fin.elim0
  fixedCount := 1
  fixedCarrier _ := 0
  parameterCount := 0

/-- A raw fixed frame with identity forward matrix and specified inverse matrix. -/
private def framedDatum (inverse : Matrix (Fin 1) (Fin 1) ℤ) : SyntaxData framedShape ℤ where
  primitive i := nomatch i
  edge i := nomatch i
  frame _ := 1
  frameInverse _ := inverse
  parameter := Fin.elim0

/-- The single entry of the forward fixed-frame matrix. -/
private def frameSlot : framedShape.Slot := .frame 0 0 0

/-- The single entry of the inverse fixed-frame matrix. -/
private def inverseFrameSlot : framedShape.Slot := .frameInverse 0 0 0

/-- The coordinate residual for the frame and inverse product. -/
private def frameEquation : MvPolynomial framedShape.Slot ℤ :=
  X frameSlot * X inverseFrameSlot - C 1

/-- The fixed frame and its inverse multiply to one in their sole coordinate. -/
private abbrev frameCondition : Presentation framedShape ℤ where
  equationCount := 0
  variableCount := Fin.elim0
  left i := nomatch i
  right i := nomatch i
  additionalCount := 1
  additional _ := frameEquation
  unitCount := 0
  unitPolynomial := Fin.elim0

/-- Evaluation of the residual uses the two named entries of the record. -/
private theorem eval_frame_equation (A : SyntaxData framedShape ℤ) :
    eval₂ (RingHom.id ℤ) A.slot frameEquation = A.frame 0 0 0 * A.frameInverse 0 0 0 - 1 := by
  calc
    _ = A.slot frameSlot * A.slot inverseFrameSlot - 1 := by
      simp only [frameEquation, eval₂_sub, eval₂_mul, eval₂_X, eval₂_C, RingHom.id_apply]
    _ = _ := rfl

/-- The written additional equation reads the forward and inverse frame entries. -/
private theorem frame_condition_iff (A : SyntaxData framedShape ℤ) :
    AdditionalAdmissible frameCondition (RingHom.id ℤ) A ↔
      A.frame 0 0 0 * A.frameInverse 0 0 0 = 1 := by
  constructor
  · intro h
    have he : eval₂ (RingHom.id ℤ) A.slot frameEquation = 0 := h.1 (0 : Fin 1)
    rw [eval_frame_equation] at he
    exact sub_eq_zero.mp he
  · intro h
    constructor
    · intro i
      change eval₂ (RingHom.id ℤ) A.slot frameEquation = 0
      exact (eval_frame_equation A).trans (sub_eq_zero.mpr h)
    · intro i
      exact Fin.elim0 i

/-- Every genuine fixed frame satisfies the additional coordinate equation. -/
private theorem frame_condition_of_structural {A : SyntaxData framedShape ℤ}
    (h : SyntaxStructurallyAdmissible frameCondition (RingHom.id ℤ) A) :
    AdditionalAdmissible frameCondition (RingHom.id ℤ) A := by
  apply (frame_condition_iff A).mpr
  have he := congrFun (congrFun (h.2.2 0).1 0) 0
  simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] using he

/-- The inverse-frame equation is invariant throughout the structural domain. -/
theorem frame_inverse_condition_comparison_invariant :
    AdditionalComparisonInvariant frameCondition (RingHom.id ℤ) := by
  intro A B hA hB _
  exact iff_of_true (frame_condition_of_structural hA) (frame_condition_of_structural hB)

/-- Identity matrices compare two records with the same forward frame, even with a wrong inverse. -/
private def rawFrameComparison : SyntaxComparison (framedDatum 1) (framedDatum 0) where
  matrix _ := 1
  inverse _ := 1
  inverse_left _ := one_mul 1
  inverse_right _ := one_mul 1
  primitive i := nomatch i
  edge i := nomatch i
  frame _ := one_mul 1
  fixedSort _ h := h.elim
  parameter := rfl

/-- The raw identity comparison crosses out of the structural domain and can change the test. -/
theorem invalid_inverse_raw_comparison :
    Nonempty (SyntaxComparison (framedDatum 1) (framedDatum 0)) ∧
    SyntaxStructurallyAdmissible frameCondition (RingHom.id ℤ) (framedDatum 1) ∧
    ¬ SyntaxStructurallyAdmissible frameCondition (RingHom.id ℤ) (framedDatum 0) ∧
    AdditionalAdmissible frameCondition (RingHom.id ℤ) (framedDatum 1) ∧
    ¬ AdditionalAdmissible frameCondition (RingHom.id ℤ) (framedDatum 0) := by
  have good : SyntaxStructurallyAdmissible frameCondition (RingHom.id ℤ) (framedDatum 1) :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ => ⟨one_mul 1, one_mul 1⟩⟩
  have bad : ¬ AdditionalAdmissible frameCondition (RingHom.id ℤ) (framedDatum 0) := by
    intro h
    have he := (frame_condition_iff _).mp h
    simp [framedDatum] at he
  exact ⟨⟨rawFrameComparison⟩, good, fun h => bad (frame_condition_of_structural h),
    frame_condition_of_structural good, bad⟩

end

end SHIGURE.ConstrainedChanges.PolynomialCandidates.CoreExamples
