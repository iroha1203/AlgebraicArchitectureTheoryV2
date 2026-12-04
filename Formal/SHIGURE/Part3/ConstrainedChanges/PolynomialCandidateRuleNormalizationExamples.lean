import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleNormalization
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialTypedCoreExamples

/-! # Identity and sign in the original rule-word presentation

Compile the rank-one zero record of `TypedCoreExamples` to a closed rule
expression. Its identity and sign letters still have different evaluations
after the normalization functor of Definition 8.5.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.RuleNormalizationExamples

open CategoryTheory PolynomialRules

private abbrev c := RingHom.id ℤ

variable {D : DiagramSignature}

/-- A vertex of the original rule graph as an object of its comparison-word quotient. -/
private abbrev quotientPoint (P : Presentation D ℤ) (a : Vertex P c) :
    SyntaxGroupoid (presentation P c) :=
  (CategoryTheory.Quotient.functor (Relation P c)).obj ((Quiver.FreeGroupoid.of (Vertex P c)).obj a)

/-- The class of a matrix letter in the original rule-word quotient. -/
private abbrev quotientLetter (P : Presentation D ℤ) (a : Vertex P c) (m : a ⟶ a) :
    quotientPoint P a ⟶ quotientPoint P a :=
  (CategoryTheory.Quotient.functor (Relation P c)).map (letter P c a a m)

/-- If two normalized letters at one actual rule vertex have equal evaluations,
the one-letter formula and the coefficient readout recover equal matrix labels. -/
private theorem labels_eq_of_normalized_evaluation_eq (P : Presentation D ℤ) (a : Vertex P c)
    (m n : a ⟶ a)
    (h : (normalPolynomialEvaluation ℤ P c).map
          ((normalizedRules P c).functor.map (quotientLetter P a m)) =
        (normalPolynomialEvaluation ℤ P c).map
          ((normalizedRules P c).functor.map (quotientLetter P a n))) : m = n := by
  let x := (coefficientNormalization P c).obj (quotientPoint P a)
  let E := encodeCoefficients P c
  let F := normalExpressionFunctor ℤ P c
  let μ : x ⟶ x := m
  let ν : x ⟶ x := n
  change (normalPolynomialEvaluation ℤ P c).map
      ((normalizedRules P c).functor.map
        ((CategoryTheory.Quotient.functor (Relation P c)).map (letter P c a a m))) =
    (normalPolynomialEvaluation ℤ P c).map
      ((normalizedRules P c).functor.map
        ((CategoryTheory.Quotient.functor (Relation P c)).map (letter P c a a n))) at h
  rw [normalizedRules_letter P c a a m, normalizedRules_letter P c a a n] at h
  have he : F.map (E.map μ) = F.map (E.map ν) :=
    (evaluation_hom_bijective P c (F.obj (E.obj x)) (F.obj (E.obj x))).injective h
  let α := encodeCoefficients_readout P c
  change μ = ν
  calc
    μ = α.inv.app x ≫ F.map (E.map μ) ≫ α.hom.app x := (NatIso.naturality_1 α μ).symm
    _ = α.inv.app x ≫ F.map (E.map ν) ≫ α.hom.app x := by rw [he]
    _ = ν := NatIso.naturality_1 α ν

/-- Coefficient equality transports a loop label to the actual candidate's endpoints. -/
private def transportLabel {A B : SyntaxData D ℤ} (h : A = B) :
    SyntaxComparison B B ≃ SyntaxComparison A A := by
  cases h
  exact Equiv.refl _

/-- Reindexing a matrix label preserves the identity label. -/
private theorem transportLabel_refl {A B : SyntaxData D ℤ} (h : A = B) :
    transportLabel h (SyntaxComparison.refl B) = SyntaxComparison.refl A := by
  cases h
  rfl

/-- Reindexing a matrix label preserves every matrix entry. -/
private theorem transportLabel_matrix {A B : SyntaxData D ℤ} (h : A = B) (m : SyntaxComparison B B)
    (s : Fin D.carrierCount) (i j : Fin (D.rank s)) :
    (transportLabel h m).matrix s i j = m.matrix s i j := by
  cases h
  rfl

/-- Compile the old normal-form vertex by the original rules and keep the sign letter at that vertex. -/
private theorem realize_sign {a : MatrixRuleVertex ℤ (rawPresentation D ℤ) c} {m : a ⟶ a}
    (distinct : (CategoryTheory.Quotient.functor (MatrixWordRelation ℤ (rawPresentation D ℤ) c)).map
        (matrixLetter ℤ (rawPresentation D ℤ) c a a
          (SyntaxComparison.refl (normalExpression ℤ (rawPresentation D ℤ) c a.candidate).data)) ≠
      (CategoryTheory.Quotient.functor (MatrixWordRelation ℤ (rawPresentation D ℤ) c)).map
        (matrixLetter ℤ (rawPresentation D ℤ) c a a m))
    (s : Fin D.carrierCount) (j : Fin (D.rank s)) (entry : m.matrix s j j = -1) :
    let P := rawPresentation D ℤ
    ∃ (b : Vertex P c) (sign : b ⟶ b),
      let idLabel := SyntaxComparison.refl b.candidate.eval.val.coefficients
      let N := (normalizedRules P c).functor
      let E := normalPolynomialEvaluation ℤ P c
      sign.matrix s j j = -1 ∧
      quotientLetter P b idLabel = 𝟙 (quotientPoint P b) ∧
      E.map (N.map (quotientLetter P b idLabel)) ≠ E.map (N.map (quotientLetter P b sign)) := by
  dsimp only
  let P := rawPresentation D ℤ
  let A := normalExpression ℤ P c a.candidate
  let written := writeRecord P c A
  let b : Vertex P c := ⟨candidateOfWritten P c written⟩
  have hv : b.candidate.eval = ((evaluation P c).obj A).toComparisonAmbient := eval_candidateOfWritten P c written
  have hc : b.candidate.eval.val.coefficients = A.data := by
    rw [hv]
    exact coefficients_evaluate A.data
  let sign : b ⟶ b := transportLabel hc m
  refine ⟨b, sign, (transportLabel_matrix hc m s j j).trans entry, ?_, ?_⟩
  · exact CategoryTheory.Quotient.sound _ (Relation.identity b)
  · intro h
    have he := labels_eq_of_normalized_evaluation_eq P b
      (SyntaxComparison.refl b.candidate.eval.val.coefficients) sign h
    have hm : SyntaxComparison.refl A.data = m := (transportLabel hc).injective
      ((transportLabel_refl hc).trans he)
    exact distinct (congrArg (fun l : a ⟶ a =>
      (CategoryTheory.Quotient.functor (MatrixWordRelation ℤ P c)).map
        (matrixLetter ℤ P c a a l)) hm)

/-- The integer sign letter of `TypedCoreExamples.identity_sign_quotient_ne` is
also an actual rule letter. The actual identity letter represents the identity,
and the normalized evaluations distinguish it from the sign letter. -/
theorem identity_sign_actual_normalization :
    ∃ (D : DiagramSignature) (s : Fin D.carrierCount) (j : Fin (D.rank s)),
      let P := rawPresentation D ℤ
      ∃ (b : Vertex P c) (sign : b ⟶ b),
        let idLabel := SyntaxComparison.refl b.candidate.eval.val.coefficients
        let N := (normalizedRules P c).functor
        let E := normalPolynomialEvaluation ℤ P c
        sign.matrix s j j = -1 ∧
        quotientLetter P b idLabel = 𝟙 (quotientPoint P b) ∧
        E.map (N.map (quotientLetter P b idLabel)) ≠ E.map (N.map (quotientLetter P b sign)) := by
  have fixture := realize_sign TypedCoreExamples.identity_sign_quotient_ne (0 : Fin 1) (0 : Fin 1) rfl
  exact ⟨_, _, _, fixture⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.RuleNormalizationExamples
