import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRulePresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialComparisonPresentation

/-!
# Fixed primitives, typed Laws, and matrix-word witnesses

Two constant unary operations on the same rank-one integer carrier separate
the fixed-value check from the written Law. On the unfixed carrier, two
different self-comparisons give words with identical endpoints.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.TypedCoreExamples

open CategoryTheory MvPolynomial
open SHIGURE.SemanticChanges
open scoped BigOperators

private abbrev shape (fixed : Bool) : DiagramSignature where
  carrierCount := 1
  rank _ := 1
  primitiveCount := 2
  arity _ := 1
  input _ _ := 0
  output _ := 0
  degree _ := 0
  fixedSort _ := fixed = true
  fixedPrimitive f := f = 0 ∧ fixed = true
  fixedPrimitive_input _ h _ := h.2
  fixedPrimitive_output _ h := h.2
  edgeCount := 0
  source := Fin.elim0
  target := Fin.elim0
  fixedCount := 0
  fixedCarrier := Fin.elim0
  parameterCount := 0

private def datum (fixed : Bool) (p q : ℤ) : SyntaxData (shape fixed) ℤ where
  primitive f _ := C (if f = 0 then p else q)
  edge i := nomatch i
  frame i := nomatch i
  frameInverse i := nomatch i
  parameter := Fin.elim0

private theorem datum_degree (fixed : Bool) (p q : ℤ) :
    (datum fixed p q).DegreeBounded := by
  classical
  intro f j ν h
  have hν : ν ≠ 0 := by
    intro he
    subst ν
    change 0 < (0 : (shape fixed).InputCoordinate f →₀ ℕ).sum (fun _ n => n) at h
    simp at h
  change MvPolynomial.coeff ν (C (if f = 0 then p else q)) = 0
  simp only [coeff_C, if_neg (Ne.symm hν)]

private abbrev fixedShape := shape true

private abbrev originalSort := fixedShape.originalSort 0

/-- The nonfixed primitive is identically zero. Its argument has the original sort. -/
private def typedLaw : TypedDiagramEquation fixedShape ℤ where
  variableCount := 1
  lawContext _ := originalSort
  output := originalSort
  left := .primitive (1 : Fin 2) (fun _ => .variable 0)
  right := .zero _

private abbrev schema : PolynomialDiagramSchema fixedShape ℤ where
  quantityKind _ := false
  lawCount := 1
  law _ := typedLaw
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  unitPolynomial := Fin.elim0

private abbrev fixedValues : PolynomialDiagramSchema.FixedValues fixedShape ℤ := fun _ _ => C 0

private abbrev coefficientMap := RingHom.id ℤ

private abbrev fixedPresentation := schema.generatedPresentation fixedValues

private theorem law_apply (p q : ℤ) {T : Type} [CommRing T] [Algebra ℤ T]
    (x : ∀ i : Fin typedLaw.variableCount, Fin (fixedShape.typedShape.rank (typedLaw.lawContext i)) → T)
    (j : Fin (fixedShape.typedShape.rank typedLaw.output)) :
    (datum true p q).evaluate.evalTyped coefficientMap x typedLaw.left j = algebraMap ℤ T q := by
  let y : fixedShape.InputCoordinate (1 : Fin 2) → T :=
    fun i => x (0 : Fin 1) ((fixedShape.typedInputEquiv (1 : Fin 2)) i).2
  change aeval y (C (if (1 : Fin 2) = 0 then p else q)) = algebraMap ℤ T q
  rw [if_neg (by decide : (1 : Fin 2) ≠ 0), aeval_C]

private theorem law_zero (p : ℤ) :
    schema.LawsHold coefficientMap (datum true p 0).evaluate := by
  intro T _ _ l x
  funext j
  change (datum true p 0).evaluate.evalTyped coefficientMap x typedLaw.left j = (0 : T)
  rw [law_apply, map_zero]

private theorem fixed_zero (q : ℤ) (f : {f : Fin fixedShape.primitiveCount // fixedShape.fixedPrimitive f})
    (j : Fin (fixedShape.rank (fixedShape.output f.val))) :
    (datum true 0 q).evaluate.coefficients.primitive f.val j =
      MvPolynomial.map coefficientMap (fixedValues f j) := by
  rw [coefficients_evaluate]
  change C (if f.val = 0 then (0 : ℤ) else q) = MvPolynomial.map coefficientMap (C 0)
  simp only [if_pos f.property.1, MvPolynomial.map_id]

/-- The prescribed primitive takes value zero and the typed Law holds on every test algebra. -/
theorem prescribed_zero_admissible :
    SemanticAdmissible fixedPresentation coefficientMap (datum true 0 0).evaluate := by
  refine ⟨?_, (schema.generated_equations_iff fixedValues coefficientMap _).mpr
    ⟨law_zero 0, fixed_zero 0⟩, fun _ _ _ i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  rw [coefficients_evaluate]
  exact datum_degree true 0 0

/-- Changing only the fixed primitive to one still satisfies the Law and fails the generated equations. -/
theorem wrong_fixed_value_rejected :
    schema.LawsHold coefficientMap (datum true 1 0).evaluate ∧
      ¬ SemanticAdmissible fixedPresentation coefficientMap (datum true 1 0).evaluate := by
  refine ⟨law_zero 1, ?_⟩
  intro h
  have hfixed := ((schema.generated_equations_iff fixedValues coefficientMap _).mp h.2.1).2
    ⟨0, rfl, rfl⟩ 0
  rw [coefficients_evaluate] at hfixed
  change (C 1 : MvPolynomial (fixedShape.InputCoordinate 0) ℤ) =
    MvPolynomial.map coefficientMap (C 0) at hfixed
  rw [MvPolynomial.map_id] at hfixed
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (MvPolynomial.C_injective _ ℤ hfixed)

/-- The admissible candidate satisfies the actual typed Law independently of the coordinate equations. -/
theorem zero_operation_law :
    schema.LawsHold coefficientMap (datum true 0 0).evaluate :=
  law_zero 0

/-- The prescribed value still matches after changing the other operation, but the Law fails at zero. -/
theorem wrong_typed_law_rejected :
    (∀ (f : {f : Fin fixedShape.primitiveCount // fixedShape.fixedPrimitive f}) j,
      (datum true 0 1).evaluate.coefficients.primitive f.val j =
      MvPolynomial.map coefficientMap (fixedValues f j)) ∧
      ¬ SemanticAdmissible fixedPresentation coefficientMap (datum true 0 1).evaluate := by
  refine ⟨fixed_zero 1, ?_⟩
  intro h
  have hlaw := ((schema.generated_equations_iff fixedValues coefficientMap _).mp h.2.1).1
  let j := Fin.cast (fixedShape.typedRank_original 0).symm (0 : Fin 1)
  have hpoint := congrFun (hlaw ℤ 0 (fun _ _ => 0)) j
  change (datum true 0 1).evaluate.evalTyped coefficientMap (fun _ _ => (0 : ℤ)) typedLaw.left j =
    (0 : ℤ) at hpoint
  rw [law_apply, map_one] at hpoint
  exact (one_ne_zero : (1 : ℤ) ≠ 0) hpoint

private abbrev wordPresentation := rawPresentation (shape false) ℤ

private def wordExpression : ExpressionObject ℤ wordPresentation coefficientMap where
  data :=
    { primitive := fun _ _ => .scalar 0
      edge := fun i => nomatch i
      frame := fun i => nomatch i
      frameInverse := fun i => nomatch i
      parameter := Fin.elim0 }
  inverse := Fin.elim0
  admissible := by
    refine ⟨?_, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    intro f j ν h
    have hd := datum_degree false 0 0 f j ν h
    change MvPolynomial.coeff ν (C (if f = 0 then (0 : ℤ) else 0)) = 0 at hd
    change MvPolynomial.coeff ν (C (0 : ℤ)) = 0
    simpa only [ite_self] using hd

private def wordVertex : MatrixRuleVertex ℤ wordPresentation coefficientMap :=
  ⟨Quotient.mk _ wordExpression⟩

private abbrev wordRecord := (normalExpression ℤ wordPresentation coefficientMap wordVertex.candidate).data

private def signMatrix : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => -1

private theorem signMatrix_square : signMatrix * signMatrix = 1 := by
  funext i j
  have hij : i = j := Subsingleton.elim _ _
  subst j
  simp only [Matrix.mul_apply, Fin.sum_univ_one, signMatrix, Matrix.one_apply_eq, neg_mul_neg, one_mul]

private def signComparison : SyntaxComparison wordRecord wordRecord where
  matrix _ := signMatrix
  inverse _ := signMatrix
  inverse_left _ := signMatrix_square
  inverse_right _ := signMatrix_square
  primitive f := by
    have hz : wordRecord.primitive f = fun _ => C (0 : ℤ) := rfl
    rw [hz]
    funext j
    simp [matrixPolynomial]
  edge i := nomatch i
  frame i := nomatch i
  fixedSort _ h := by cases h
  parameter := rfl

private abbrev wordPoint := (Quiver.FreeGroupoid.of (MatrixRuleVertex ℤ wordPresentation coefficientMap)).obj
  wordVertex

private abbrev identityLetter := matrixLetter ℤ wordPresentation coefficientMap wordVertex wordVertex
  (SyntaxComparison.refl wordRecord)

private abbrev signLetter := matrixLetter ℤ wordPresentation coefficientMap wordVertex wordVertex
  signComparison

private theorem wordLetter_eval (m : SyntaxComparison wordRecord wordRecord) :
    (matrixWordNormalization ℤ wordPresentation coefficientMap).map
      (matrixLetter ℤ wordPresentation coefficientMap wordVertex wordVertex m) = m := by
  let a := (CategoryTheory.Quotient.functor (MatrixWordRelation ℤ wordPresentation coefficientMap)).obj wordPoint
  exact normalExpressionFunctor_oneLetter ℤ wordPresentation coefficientMap a a m

private theorem identity_sign_comparisons_ne : SyntaxComparison.refl wordRecord ≠ signComparison := by
  intro h
  have hentry := congrArg (fun m : SyntaxComparison wordRecord wordRecord => m.matrix 0 0 0) h
  exact (by decide : (1 : ℤ) ≠ -1) (by
    simpa only [SyntaxComparison.refl, signComparison, Matrix.one_apply_eq, signMatrix] using hentry)

/-- The identity matrix letter is related to the empty word at its endpoint. -/
theorem identity_word_related :
    MatrixWordRelation ℤ wordPresentation coefficientMap identityLetter (𝟙 wordPoint) :=
  MatrixWordRelation.identity wordVertex

/-- At the same endpoint the sign and identity letters have distinct matrices, so no relation connects them. -/
theorem sign_identity_words_unrelated :
    ¬ MatrixWordRelation ℤ wordPresentation coefficientMap identityLetter signLetter := by
  intro h
  have he := matrixWordRelation_sound ℤ wordPresentation coefficientMap wordPoint wordPoint
    identityLetter signLetter h
  simp only [wordLetter_eval] at he
  exact identity_sign_comparisons_ne he

private abbrev wordQuotient :=
  CategoryTheory.Quotient.functor (MatrixWordRelation ℤ wordPresentation coefficientMap)

/-- The identity and sign letters give distinct endomorphisms in the quotient groupoid. -/
theorem identity_sign_quotient_ne : wordQuotient.map identityLetter ≠ wordQuotient.map signLetter := by
  intro h
  let F := normalExpressionFunctor ℤ wordPresentation coefficientMap
  have he := congrArg (fun f : wordQuotient.obj wordPoint ⟶ wordQuotient.obj wordPoint => F.map f) h
  change (matrixWordNormalization ℤ wordPresentation coefficientMap).map identityLetter =
    (matrixWordNormalization ℤ wordPresentation coefficientMap).map signLetter at he
  simp only [wordLetter_eval] at he
  exact identity_sign_comparisons_ne he

end SHIGURE.ConstrainedChanges.PolynomialCandidates.TypedCoreExamples
