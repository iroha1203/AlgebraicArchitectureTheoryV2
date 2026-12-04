import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRulePresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialComparisonPresentation

/-! # Comparison of the admissible-rule and normal-form evaluators

An original closed expression gives its coefficient record by evaluation
and extraction. Each matrix letter is recovered exactly from its computed
comparison, and a normalized word in the existing quotient uses the canonical
expression for that coefficient record.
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
    { obj := fun A => ⟨A.toComparisonAmbient, A.property⟩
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

/-- Extract the complete coefficient record of every actual rule expression and
the matrix label of every evaluated comparison word. -/
def coefficientNormalization : SyntaxGroupoid (presentation P c) ⥤ SyntaxObject P c where
  obj a := extractObject P c ((actualEvaluation P c).obj a)
  map {a b} f :=
    (matrixMeaning c ((ruleEvaluation P c).obj a).obj
      ((ruleEvaluation P c).obj b).obj).symm ((ruleEvaluation P c).map f).hom
  map_id a := by
    rewrite [(ruleEvaluation P c).map_id, ObjectProperty.FullSubcategory.id_hom,
      matrixMeaning_symm_id]
    rfl
  map_comp f g := by
    rewrite [(ruleEvaluation P c).map_comp, ObjectProperty.FullSubcategory.comp_hom,
      matrixMeaning_symm_comp]
    rfl

/-- Every actual closed expression yields exactly the coefficients of its
evaluated primitive operations, edges, frames and retained parameters. -/
theorem coefficientNormalization_coefficients (a : SyntaxGroupoid (presentation P c)) :
    ((coefficientNormalization P c).obj a).data =
      a.as.as.candidate.eval.val.coefficients := rfl

/-- Normalization of a positive comparison letter returns its exact matrix
and inverse-matrix arrays, together with the original compatibility equations. -/
theorem coefficientNormalization_letter (a b : Vertex P c) (m : a ⟶ b) :
    (coefficientNormalization P c).map ((CategoryTheory.Quotient.functor (Relation P c)).map
      (letter P c a b m)) = m := by
  change (matrixMeaning c a.candidate.eval b.candidate.eval).symm
    (((ruleEvaluation P c).map ((CategoryTheory.Quotient.functor (Relation P c)).map
      (letter P c a b m))).hom) = m
  rw [evaluation_letter, Equiv.symm_apply_apply]

/-- Evaluation of an extracted record gives the original record. Its comparison
is the same raw recovery used by the matrix-label bijection. -/
private def coefficientRecovery (a : SyntaxGroupoid (presentation P c)) :
    (evaluation P c).obj ((coefficientNormalization P c).obj a) ≅
      (actualEvaluation P c).obj a :=
  let i := recoveredIso c ((ruleEvaluation P c).obj a).obj
  { hom := i.hom
    inv := i.inv
    hom_inv_id := i.hom_inv_id
    inv_hom_id := i.inv_hom_id }

/-- The strict coefficient normalization evaluates to the original evaluator
on all words in the presented groupoid. -/
def coefficientNormalization_evaluation :
    coefficientNormalization P c ⋙ evaluation P c ≅ actualEvaluation P c :=
  NatIso.ofComponents (coefficientRecovery P c) (by
    intro a b f
    apply (cancel_epi (coefficientRecovery P c a).inv).mp
    change (coefficientRecovery P c a).inv ≫
        (evaluation P c).map ((coefficientNormalization P c).map f) ≫
          (coefficientRecovery P c b).hom =
      (coefficientRecovery P c a).inv ≫ (coefficientRecovery P c a).hom ≫
        (actualEvaluation P c).map f
    rw [(coefficientRecovery P c a).inv_hom_id_assoc]
    exact (matrixMeaning c ((ruleEvaluation P c).obj a).obj
      ((ruleEvaluation P c).obj b).obj).apply_symm_apply ((ruleEvaluation P c).map f).hom)

/-- Use the canonical finite-sum expression for each entry of a coefficient
record, then take its class in Definition 8.5's existing normal-form quotient. -/
def normalFormObject (A : SyntaxObject P c) : NormalExpressionGroupoid R P c :=
  ⟨⟨⟨Quotient.mk _ ⟨ExpressionData.encode A.data, A.inverse,
    by simpa only [ExpressionData.normalize_encode] using A.admissible⟩⟩⟩⟩

/-- Normalizing the canonical expression returns the coefficient record exactly. -/
theorem normalFormObject_readout (A : SyntaxObject P c) :
    (normalExpressionFunctor R P c).obj (normalFormObject P c A) = A :=
  SyntaxObject.ext_data P c _ _ (ExpressionData.normalize_encode A.data)

/-- Use the equality of the readout and the input to type the encoded matrices. -/
private def normalFormIso (A : SyntaxObject P c) :
    (normalExpressionFunctor R P c).obj (normalFormObject P c A) ≅ A :=
  eqToIso (normalFormObject_readout P c A)

/-- The canonical expression on objects and the existing matrix one-letter
construction on arrows realize an explicit functor into the word quotient. -/
def encodeCoefficients : SyntaxObject P c ⥤ NormalExpressionGroupoid R P c where
  obj := normalFormObject P c
  map {a b} f := matrixOneLetter R P c (normalFormObject P c a) (normalFormObject P c b)
    ((normalFormIso P c a).hom ≫ f ≫ (normalFormIso P c b).inv)
  map_id a := by
    apply (normalExpressionFullyFaithful R P c).map_injective
    rw [normalExpressionFunctor_oneLetter, (normalExpressionFunctor R P c).map_id]
    exact (congrArg ((normalFormIso P c a).hom ≫ ·)
      (Category.id_comp (normalFormIso P c a).inv)).trans (normalFormIso P c a).hom_inv_id
  map_comp f g := by
    apply (normalExpressionFullyFaithful R P c).map_injective
    simp only [(normalExpressionFunctor R P c).map_comp, normalExpressionFunctor_oneLetter,
      Category.assoc, Iso.inv_hom_id_assoc]

/-- The one-letter encoder reads back the coefficient comparison, with the
canonical endpoint identifications. -/
def encodeCoefficients_readout :
    encodeCoefficients P c ⋙ normalExpressionFunctor R P c ≅ 𝟭 (SyntaxObject P c) :=
  NatIso.ofComponents (normalFormIso P c) (by
    intro a b f
    change (normalExpressionFunctor R P c).map (matrixOneLetter R P c _ _
      ((normalFormIso P c a).hom ≫ f ≫ (normalFormIso P c b).inv)) ≫
        (normalFormIso P c b).hom = (normalFormIso P c a).hom ≫ f
    simp only [normalExpressionFunctor_oneLetter, Category.assoc, Iso.inv_hom_id,
      Category.comp_id])

/-- Normalize actual rule expressions and words in the existing coefficient
expression and comparison-word quotient. -/
def normalizedRulesFunctor :
    SyntaxGroupoid (presentation P c) ⥤ NormalExpressionGroupoid R P c :=
  coefficientNormalization P c ⋙ encodeCoefficients P c

/-- The explicit normalization commutes with evaluation on the entire quotient. -/
private def normalizedRulesFunctor_evaluation :
    normalizedRulesFunctor P c ⋙ normalPolynomialEvaluation R P c ≅ actualEvaluation P c := by
  let C := coefficientNormalization P c
  let E := encodeCoefficients P c
  let N := normalExpressionFunctor R P c
  let F := evaluation P c
  exact (Functor.associator (C ⋙ E) N F).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (Functor.associator C E N) F ≪≫
    CategoryTheory.Functor.isoWhiskerRight
      (CategoryTheory.Functor.isoWhiskerLeft C (encodeCoefficients_readout P c)) F ≪≫
    CategoryTheory.Functor.isoWhiskerRight C.rightUnitor F ≪≫
    coefficientNormalization_evaluation P c

/-- The equivalence to the existing normal-form groupoid has the explicit
coefficient and matrix normalization as its forward functor. -/
def normalizedRules : SyntaxGroupoid (presentation P c) ≌ NormalExpressionGroupoid R P c := by
  letI : (actualEvaluation P c).IsEquivalence := (actualEquivalence P c).isEquivalence_functor
  letI : (normalizedRulesFunctor P c ⋙ normalPolynomialEvaluation R P c).IsEquivalence :=
    Functor.isEquivalence_of_iso (normalizedRulesFunctor_evaluation P c).symm
  letI := normalPolynomialEvaluation_isEquivalence R P c
  letI := Functor.isEquivalence_of_comp_right (normalizedRulesFunctor P c)
    (normalPolynomialEvaluation R P c)
  exact (normalizedRulesFunctor P c).asEquivalence

/-- Comparison with the earlier expression normalization commutes on the entire quotient groupoid. -/
def normalizedRules_evaluation :
    (normalizedRules P c).functor ⋙ normalPolynomialEvaluation R P c ≅ actualEvaluation P c :=
  normalizedRulesFunctor_evaluation P c

/-- Reading the normalized expression gives the actual rule expression's
complete coefficient array as an equality of data. -/
theorem normalizedRules_coefficients (a : SyntaxGroupoid (presentation P c)) :
    ((normalExpressionFunctor R P c).obj ((normalizedRules P c).functor.obj a)).data =
      a.as.as.candidate.eval.val.coefficients :=
  congrArg SyntaxObject.data (normalFormObject_readout P c ((coefficientNormalization P c).obj a))

/-- Equal coefficient arrays give literally the same normal-form object. -/
theorem normalizedRules_obj_eq_iff (a b : SyntaxGroupoid (presentation P c)) :
    (normalizedRules P c).functor.obj a = (normalizedRules P c).functor.obj b ↔
      a.as.as.candidate.eval.val.coefficients = b.as.as.candidate.eval.val.coefficients := by
  constructor
  · intro h
    rw [← normalizedRules_coefficients P c a, ← normalizedRules_coefficients P c b, h]
  · intro h
    exact congrArg (normalFormObject P c) (SyntaxObject.ext_data P c
      ((coefficientNormalization P c).obj a) ((coefficientNormalization P c).obj b) h)

/-- A comparison generator is sent to the existing one-letter encoder with
its original matrix label, calculated in the strictly extracted endpoint records. -/
theorem normalizedRules_letter (a b : Vertex P c) (m : a ⟶ b) :
    let Q := CategoryTheory.Quotient.functor (Relation P c)
    let V := Quiver.FreeGroupoid.of (Vertex P c)
    let x := (coefficientNormalization P c).obj (Q.obj (V.obj a))
    let y := (coefficientNormalization P c).obj (Q.obj (V.obj b))
    (normalizedRules P c).functor.map (Q.map (letter P c a b m)) =
      (encodeCoefficients P c).map (show x ⟶ y from m) := by
  dsimp only
  change (encodeCoefficients P c).map ((coefficientNormalization P c).map
    ((CategoryTheory.Quotient.functor (Relation P c)).map (letter P c a b m))) = _
  rw [coefficientNormalization_letter]

/-- For every independent candidate the concrete compiled expression is sent back to its given record. -/
theorem eval_written_normal (A : SyntaxObject P c) :
    (actualEvaluation P c).obj
      ⟨⟨⟨candidateOfWritten P c (writeRecord P c A)⟩⟩⟩ = (evaluation P c).obj A := by
  apply Subtype.ext
  exact congrArg (fun X : SemanticObject P.comparisonAmbient c => X.val)
    (eval_candidateOfWritten P c (writeRecord P c A))

end SHIGURE.ConstrainedChanges.PolynomialCandidates.PolynomialRules
