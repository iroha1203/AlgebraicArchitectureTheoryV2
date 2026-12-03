import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleGeneration
import Mathlib.CategoryTheory.HomCongr

/-! # Matrix presentations of the original admissible-rule evaluator

The vertices here are the actual recursively evaluated expressions of
Definition 8.1. A letter consists of the invertible matrix arrays compatible
with the coefficients of its endpoints. Their evaluation preserves identity,
matrix multiplication, and inverse. The three explicit
word relations reduce every path to a single letter. This also identifies
different expressions having the same normalized coefficients.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.PolynomialRules
open CategoryTheory
open PolynomialDiagramSchema

variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]
variable (P : Presentation D k) (c : k →+* R)

/-- All the true comparison matrices between the coefficients of two evaluated records. -/
abbrev MatrixLabel (A B : SemanticObject (rawPresentation D k) c) :=
  SyntaxComparison A.val.coefficients B.val.coefficients

/-- Evaluation of the recovered array is the original ambient record. -/
def recoveredIso (A : SemanticObject (rawPresentation D k) c) :
    (evaluation (rawPresentation D k) c).obj (extractObject _ c A) ≅ A :=
  eqToIso (Subtype.ext (evaluate_coefficients A.val))

/-- Compare actual generator labels to the natural comparisons used as arrows of the ambient groupoid.
Both inverse matrices and all primitive squares are recovered by the coefficient hom bijection. -/
def matrixMeaning (A B : SemanticObject (rawPresentation D k) c) :
    MatrixLabel c A B ≃ (A ⟶ B) :=
  (Equiv.ofBijective _ (evaluation_hom_bijective _ c (extractObject _ c A) (extractObject _ c B))).trans
    ((recoveredIso c A).homCongr (recoveredIso c B))

/-- Identity labels evaluate to actual identity comparisons. -/
theorem matrixMeaning_id (A : SemanticObject (rawPresentation D k) c) :
    matrixMeaning c A A (SyntaxComparison.refl A.val.coefficients) = 𝟙 A := by
  change (recoveredIso c A).inv ≫ (evaluation _ c).map (𝟙 (extractObject _ c A)) ≫
    (recoveredIso c A).hom = 𝟙 A
  simp

/-- The matrix product evaluates to composition for every pair of labels. -/
theorem matrixMeaning_comp (A B C : SemanticObject (rawPresentation D k) c)
    (m : MatrixLabel c A B) (n : MatrixLabel c B C) :
    matrixMeaning c A C (m.trans n) = matrixMeaning c A B m ≫ matrixMeaning c B C n := by
  change (recoveredIso c A).homCongr (recoveredIso c C)
    ((evaluation _ c).map ((show extractObject _ c A ⟶ extractObject _ c B from m) ≫ n)) = _
  rw [Functor.map_comp, Iso.homCongr_comp]
  rfl

/-- Inversion of a matrix label evaluates to the inverse record comparison. -/
theorem matrixMeaning_inverse (A B : SemanticObject (rawPresentation D k) c)
    (m : MatrixLabel c A B) :
    matrixMeaning c B A (SyntaxComparison.symm m) = Groupoid.inv (matrixMeaning c A B m) := by
  apply (cancel_epi (matrixMeaning c A B m)).mp
  rw [← matrixMeaning_comp]
  have h : m.trans m.symm = SyntaxComparison.refl A.val.coefficients :=
    Groupoid.comp_inv (obj := SyntaxObject (rawPresentation D k) c)
      (show extractObject _ c A ⟶ extractObject _ c B from m)
  rw [h, matrixMeaning_id, Groupoid.comp_inv]

/-- The one-letter matrix for an identity comparison is the identity array. -/
theorem matrixMeaning_symm_id (A : SemanticObject (rawPresentation D k) c) :
    (matrixMeaning c A A).symm (𝟙 A) = SyntaxComparison.refl A.val.coefficients := by
  apply (matrixMeaning c A A).injective
  rw [Equiv.apply_symm_apply, matrixMeaning_id]

/-- The matrix of a composite is computed by multiplying its two matrix labels. -/
theorem matrixMeaning_symm_comp (A B C : SemanticObject (rawPresentation D k) c)
    (f : A ⟶ B) (g : B ⟶ C) :
    (matrixMeaning c A C).symm (f ≫ g) =
      SyntaxComparison.trans ((matrixMeaning c A B).symm f) ((matrixMeaning c B C).symm g) := by
  apply (matrixMeaning c A C).injective
  simp only [matrixMeaning_comp, Equiv.apply_symm_apply]

/-- The label of an inverse comparison consists of the original inverse matrices. -/
theorem matrixMeaning_symm_inverse (A B : SemanticObject (rawPresentation D k) c) (f : A ⟶ B) :
    (matrixMeaning c B A).symm (Groupoid.inv f) =
      SyntaxComparison.symm ((matrixMeaning c A B).symm f) := by
  apply (matrixMeaning c B A).injective
  simp only [matrixMeaning_inverse, Equiv.apply_symm_apply]

/-- The original rule graph has all compatible matrices as comparison generators.
Its evaluation uses the coefficient hom bijection to interpret each array. -/
abbrev graph : RuleComparisonGraph (data P c) where
  Edge a b := MatrixLabel c a.eval b.eval
  meaning {a b} m := matrixMeaning c a.eval b.eval m

/-- Actual closed candidates as vertices of the original rule graph. -/
abbrev Vertex := RuleVertex (graph P c)

/-- Arbitrary positive and inverse comparison words of the actual rule system. -/
abbrev Words := FreeRuleGroupoid (graph P c)

/-- The positive one-letter rule word for the specified matrix array. -/
def letter (a b : Vertex P c) (m : a ⟶ b) :
    (Quiver.FreeGroupoid.of (Vertex P c)).obj a ⟶ (Quiver.FreeGroupoid.of (Vertex P c)).obj b :=
  (Quiver.FreeGroupoid.of (Vertex P c)).map m

/-- The three relations of Definition 8.5 are identity, matrix multiplication
and inversion of the actual letter labels. -/
inductive Relation : HomRel (Words P c)
  | identity (a : Vertex P c) :
      Relation (letter P c a a (SyntaxComparison.refl a.candidate.eval.val.coefficients)) (𝟙 _)
  | product (a b d : Vertex P c) (m : a ⟶ b) (n : b ⟶ d) :
      Relation (letter P c a b m ≫ letter P c b d n)
        (letter P c a d (SyntaxComparison.trans m n))
  | inverse (a b : Vertex P c) (m : a ⟶ b) :
      Relation (Groupoid.inv (letter P c a b m))
        (letter P c b a (SyntaxComparison.symm m))

/-- A concrete presentation in the original API of Definition 8.1. -/
def presentation : RulePresentation (data P c) where
  graph := graph P c
  relation := Relation P c

/-- Free-word evaluation on a generator interprets its specified matrices. -/
private theorem free_letter (a b : Vertex P c) (m : a ⟶ b) :
    (graph P c).freeEvaluation.map (letter P c a b m) =
      matrixMeaning c a.candidate.eval b.candidate.eval m := by
  change (Paths.lift (Quiver.Symmetrify.lift (graph P c).prefunctor)).map m.toPosPath = _
  exact Paths.lift_toPath _ m.toPos

/-- The free evaluator sends formal inverse words to inverse record comparisons. -/
private theorem free_inv {a b : Words P c} (f : a ⟶ b) :
    (graph P c).freeEvaluation.map (Groupoid.inv f) =
      Groupoid.inv ((graph P c).freeEvaluation.map f) := by
  simpa only [Groupoid.inv_eq_inv] using (graph P c).freeEvaluation.map_inv f

/-- The primitive evaluation of the presentation respects all three generating relations. -/
theorem relationsSound : RelationsSound (presentation P c) := by
  intro a b f g h
  change (graph P c).freeEvaluation.map f = (graph P c).freeEvaluation.map g
  cases h with
  | identity a =>
    rewrite [free_letter, (graph P c).freeEvaluation.map_id, matrixMeaning_id]
    rfl
  | product a b d m n =>
    rewrite [(graph P c).freeEvaluation.map_comp, free_letter, free_letter, free_letter,
      matrixMeaning_comp]
    rfl
  | inverse a b m =>
    rewrite [free_inv, free_letter, free_letter, matrixMeaning_inverse]
    rfl

/-- The original Proposition 8.2 evaluator on the generated polynomial rule system. -/
def ruleEvaluation := evaluationFunctor (presentation P c) (predicates P c)
  (locallySound P c) (relationsSound P c)

/-- The actual quotient evaluator sends a one-letter matrix word to its natural comparison. -/
theorem evaluation_letter (a b : Vertex P c) (m : a ⟶ b) :
    ((ruleEvaluation P c).map ((CategoryTheory.Quotient.functor (Relation P c)).map
      (letter P c a b m))).hom =
        matrixMeaning c a.candidate.eval b.candidate.eval m := free_letter P c a b m

/-- Induction over comparison words uses the public quotient and path APIs.
The two letter cases distinguish positive generators from their formal inverses. -/
private theorem words_induction
    (M : ∀ {a b : Words P c}, (a ⟶ b) → Prop)
    (hid : ∀ a, M (𝟙 a))
    (hcomp : ∀ {a b d : Words P c}
      (f : a ⟶ b) (g : b ⟶ d), M f → M g → M (f ≫ g))
    (hletter : ∀ (a b : Vertex P c) (m : a ⟶ b),
      M (letter P c a b m))
    (hinverse : ∀ (a b : Vertex P c) (m : a ⟶ b),
      M (Groupoid.inv (letter P c a b m))) :
    ∀ {a b : Words P c} (f : a ⟶ b), M f := by
  intro a b f
  refine CategoryTheory.Quotient.induction (r :=
    @Quiver.FreeGroupoid.redStep (Vertex P c) _) (P := M) ?_ f
  intro x y p
  induction p using Paths.induction with
  | id =>
      simpa only [Functor.map_id] using hid _
  | comp p q ih =>
      rw [Functor.map_comp]
      apply hcomp _ _ ih
      cases q with
      | inl m => exact hletter _ _ m
      | inr m => exact hinverse _ _ m

/-- Recover the full matrix array of a natural comparison between two candidate values. -/
private abbrev labelOf (a b : Vertex P c) (f : a.candidate.eval ⟶ b.candidate.eval) :
    a ⟶ b :=
  (matrixMeaning c a.candidate.eval b.candidate.eval).symm f

/-- The three defining relations reduce every free comparison word to the
letter for its interpreted matrix. -/
private theorem word_oneLetter {a b : Words P c} (f : a ⟶ b) :
    (CategoryTheory.Quotient.functor (Relation P c)).map
      (letter P c a.as b.as (labelOf P c a.as b.as ((graph P c).freeEvaluation.map f))) =
    (CategoryTheory.Quotient.functor (Relation P c)).map f := by
  let Q := CategoryTheory.Quotient.functor (Relation P c)
  refine words_induction P c (M := fun {a b} f =>
    Q.map (letter P c a.as b.as (labelOf P c a.as b.as ((graph P c).freeEvaluation.map f))) =
      Q.map f) ?_ ?_ ?_ ?_ f
  · intro a
    rw [(graph P c).freeEvaluation.map_id]
    have ha : labelOf P c a.as a.as (𝟙 ((graph P c).freeEvaluation.obj a)) =
        SyntaxComparison.refl a.as.candidate.eval.val.coefficients :=
      matrixMeaning_symm_id c a.as.candidate.eval
    rw [ha]
    exact CategoryTheory.Quotient.sound _ (Relation.identity a.as)
  · intro a b d f g hf hg
    let mf := labelOf P c a.as b.as ((graph P c).freeEvaluation.map f)
    let mg := labelOf P c b.as d.as ((graph P c).freeEvaluation.map g)
    rw [(graph P c).freeEvaluation.map_comp]
    have hfg : labelOf P c a.as d.as
        ((graph P c).freeEvaluation.map f ≫ (graph P c).freeEvaluation.map g) =
          SyntaxComparison.trans mf mg :=
      matrixMeaning_symm_comp c a.as.candidate.eval b.as.candidate.eval d.as.candidate.eval
        ((graph P c).freeEvaluation.map f) ((graph P c).freeEvaluation.map g)
    rw [hfg]
    calc
      Q.map (letter P c a.as d.as (SyntaxComparison.trans mf mg)) =
          Q.map (letter P c a.as b.as mf ≫ letter P c b.as d.as mg) :=
        (CategoryTheory.Quotient.sound _ (Relation.product a.as b.as d.as mf mg)).symm
      _ = Q.map f ≫ Q.map g :=
        (Q.map_comp _ _).trans (congrArg₂ (· ≫ ·) hf hg)
      _ = Q.map (f ≫ g) := (Q.map_comp f g).symm
  · intro a b m
    rw [free_letter]
    let M := matrixMeaning c a.candidate.eval b.candidate.eval
    change Q.map (letter P c a b (labelOf P c a b (M m))) = Q.map (letter P c a b m)
    have hm : labelOf P c a b (M m) = m := M.symm_apply_apply m
    rw [hm]
  · intro a b m
    rw [free_inv, free_letter]
    let M := matrixMeaning c a.candidate.eval b.candidate.eval
    change Q.map (letter P c b a (labelOf P c b a (Groupoid.inv (M m)))) =
      Q.map (Groupoid.inv (letter P c a b m))
    have hm : labelOf P c b a (Groupoid.inv (M m)) = SyntaxComparison.symm m :=
      (matrixMeaning_symm_inverse c a.candidate.eval b.candidate.eval (M m)).trans
        (congrArg SyntaxComparison.symm (M.symm_apply_apply m))
    rw [hm]
    exact (CategoryTheory.Quotient.sound _ (Relation.inverse a b m)).symm

/-- Recover a natural comparison as its matrix letter in the original syntax groupoid. -/
def oneLetter (a b : SyntaxGroupoid (presentation P c))
    (m : (ruleEvaluation P c).obj a ⟶ (ruleEvaluation P c).obj b) : a ⟶ b :=
  (CategoryTheory.Quotient.functor (Relation P c)).map
    (letter P c a.as.as b.as.as (labelOf P c a.as.as b.as.as m.hom))

/-- Every quotient word is exactly the one-letter form of its evaluated comparison. -/
theorem oneLetter_evaluation (a b : SyntaxGroupoid (presentation P c)) (f : a ⟶ b) :
    oneLetter P c a b ((ruleEvaluation P c).map f) = f := by
  refine CategoryTheory.Quotient.induction (r := Relation P c) (P := fun {a b} f =>
    oneLetter P c a b ((ruleEvaluation P c).map f) = f) ?_ f
  intro a b f
  exact word_oneLetter P c f

/-- The original evaluator is fully faithful on all matrix words and all natural comparisons. -/
def ruleFullyFaithful : (ruleEvaluation P c).FullyFaithful where
  preimage := fun {a b} => oneLetter P c a b
  map_preimage := by
    intro a b m
    apply ObjectProperty.hom_ext
    exact (evaluation_letter P c a.as.as b.as.as (labelOf P c a.as.as b.as.as m.hom)).trans
      ((matrixMeaning c a.as.as.candidate.eval b.as.as.candidate.eval).apply_symm_apply m.hom)
  preimage_map := fun {a b} => oneLetter_evaluation P c a b

/-- The actual evaluator of Proposition 8.2 recovers every independent admissible record.
The inverse on objects compiles coefficient expressions and registers *all* matrix entries. -/
theorem ruleEvaluation_isEquivalence : (ruleEvaluation P c).IsEquivalence where
  faithful := (ruleFullyFaithful P c).faithful
  full := (ruleFullyFaithful P c).full
  essSurj := Functor.essSurj_of_surj (F := ruleEvaluation P c) (by
    intro A
    let model : SemanticObject P c := ⟨A.obj.val, A.property⟩
    obtain ⟨e, he⟩ := exists_ruleCandidate P c model
    refine ⟨⟨⟨⟨e⟩⟩⟩, ?_⟩
    have h : e.eval = A.obj := he
    cases A with
    | mk obj property =>
      change CategoryTheory.ObjectProperty.FullSubcategory.mk e.eval _ = _
      cases h
      rfl)

/-- The original rule evaluator at the actual generated presentation of Definition 8.5. -/
theorem generated_ruleEvaluation (S : PolynomialDiagramSchema D k) (v : FixedValues D k)
    (extra : AdditionalComparisonInvariant (S.generatedPresentation v) c) :
    ComparisonInvariant (data (S.generatedPresentation v) c) (predicates (S.generatedPresentation v) c) ∧
    (ruleEvaluation (S.generatedPresentation v) c).IsEquivalence :=
  ⟨comparisonInvariant S v c extra, ruleEvaluation_isEquivalence _ c⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.PolynomialRules
