import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRulePresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialComparisonPresentation

/-! # Comparison of the admissible-rule and normal-form evaluators

Both evaluators now have the same independent semantic target. The comparison
identifies the meaning of every original comparison word and its normal-form
representative. On the generators, coefficient extraction is the inverse of
evaluation and a one-letter matrix is the inverse on hom-sets.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.PolynomialRules

open CategoryTheory
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]
variable (P : Presentation D k) (c : k →+* R)

/-- The two full groupoids use the same independent semantic records and comparisons. -/
def semanticReadout : AdmissibleGroupoid (data P c) (predicates P c) ⥤ SemanticObject P c where
  obj A := ⟨A.obj.val, A.property⟩
  map f := f.hom

/-- Independent admissible records retain exactly the output data of the original rules. -/
def semanticReadoutEquivalence : AdmissibleGroupoid (data P c) (predicates P c) ≌ SemanticObject P c where
  functor := semanticReadout P c
  inverse :=
    { obj := fun A => ⟨A.raw, A.property⟩
      map := fun f => ObjectProperty.homMk f }
  unitIso := NatIso.ofComponents (fun A => eqToIso (by cases A; rfl))
    (by
      intro A B f
      simp
      apply ObjectProperty.hom_ext
      rfl)
  counitIso := NatIso.ofComponents (fun A => eqToIso (by cases A; rfl))
    (by
      intro A B f
      simp
      rfl)

/-- The literal rule evaluator at all independent natural operations. -/
def actualEvaluation := ruleEvaluation P c ⋙ semanticReadout P c

/-- Both object extraction and the one-letter reconstruction apply to the original rule system. -/
def actualEquivalence : SyntaxGroupoid (presentation P c) ≌ SemanticObject P c := by
  letI := ruleEvaluation_isEquivalence P c
  exact (ruleEvaluation P c).asEquivalence.trans (semanticReadoutEquivalence P c)

/-- Read a rule word in the existing comparison-word quotient using the independent evaluation. -/
def normalizedRules : SyntaxGroupoid (presentation P c) ≌ NormalExpressionGroupoid R P c := by
  letI := normalPolynomialEvaluation_isEquivalence R P c
  exact (actualEquivalence P c).trans (normalPolynomialEvaluation R P c).asEquivalence.symm

/-- Comparison with the earlier expression normalization commutes on the entire quotient groupoid. -/
def normalizedRules_evaluation :
    (normalizedRules P c).functor ⋙ normalPolynomialEvaluation R P c ≅ actualEvaluation P c := by
  letI := normalPolynomialEvaluation_isEquivalence R P c
  let E := (normalPolynomialEvaluation R P c).asEquivalence
  exact (Functor.associator (actualEvaluation P c) E.inverse E.functor) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (actualEvaluation P c) E.counitIso ≪≫
      (actualEvaluation P c).rightUnitor

/-- For every independent candidate the concrete compiled expression is sent back to its given record. -/
theorem eval_written_normal (A : SyntaxObject P c) :
    (actualEvaluation P c).obj
      ⟨⟨⟨candidateOfWritten P c (writeRecord P c A)⟩⟩⟩ = (evaluation P c).obj A := by
  apply Subtype.ext
  exact congrArg (fun X : SemanticObject (rawPresentation D k) c => X.val)
    (eval_candidateOfWritten P c (writeRecord P c A))

end SHIGURE.ConstrainedChanges.PolynomialCandidates.PolynomialRules
