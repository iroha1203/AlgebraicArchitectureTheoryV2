import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialExpressionRules
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Quotient

/-! # Comparison words for polynomial candidates

Definition 8.1 presents comparisons by words between candidate vertices. For
Definition 8.5 the vertices are closed polynomial expressions modulo their
coefficient normal form. A letter consists of typed invertible matrices
satisfying the primitive, edge, frame, fixed-sort and parameter equations.
The three generating relations use identity, multiplication and inversion
of these matrices. The one-letter form gives the inverse on each hom-set.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates

open CategoryTheory

variable (R : Type u) [CommRing R] {D : DiagramSignature} {k : Type u} [CommRing k]
variable (P : Presentation D k) (c : k →+* R)

/-- The vertices of the polynomial rule graph use the permitted coefficient
normal form for scalar, variable, sum and product expressions. -/
structure MatrixRuleVertex where
  candidate : NormalExpressionObject R P c

/-- A generator is the array of matrices and inverse matrices in
`SyntaxComparison`, including polynomial substitution, all edge squares,
fixed frames, identity on fixed sorts, and equality of retained parameters. -/
instance matrixRuleQuiver : Quiver (MatrixRuleVertex R P c) where
  Hom a b := SyntaxComparison (normalExpression R P c a.candidate).data
    (normalExpression R P c b.candidate).data

/-- Comparison words have arbitrary composable letters and formal inverses. -/
abbrev MatrixComparisonWords := Quiver.FreeGroupoid (MatrixRuleVertex R P c)

/-- The positive one-letter word belonging to a compatible matrix family. -/
def matrixLetter (a b : MatrixRuleVertex R P c) (m : a ⟶ b) :
    (Quiver.FreeGroupoid.of (MatrixRuleVertex R P c)).obj a ⟶
      (Quiver.FreeGroupoid.of (MatrixRuleVertex R P c)).obj b :=
  (Quiver.FreeGroupoid.of (MatrixRuleVertex R P c)).map m

/-- The three relations of Definition 8.5. For composable letters `m,n`
the forward entry is `n.matrix s * m.matrix s` and the inverse entry
is `m.inverse s * n.inverse s`, as computed by `SyntaxComparison.trans`. -/
inductive MatrixWordRelation : HomRel (MatrixComparisonWords R P c)
  | identity (a : MatrixRuleVertex R P c) :
      MatrixWordRelation (matrixLetter R P c a a
        (SyntaxComparison.refl (normalExpression R P c a.candidate).data))
        (𝟙 ((Quiver.FreeGroupoid.of (MatrixRuleVertex R P c)).obj a))
  | product (a b d : MatrixRuleVertex R P c) (m : a ⟶ b) (n : b ⟶ d) :
      MatrixWordRelation (matrixLetter R P c a b m ≫ matrixLetter R P c b d n)
        (matrixLetter R P c a d (SyntaxComparison.trans m n))
  | inverse (a b : MatrixRuleVertex R P c) (m : a ⟶ b) :
      MatrixWordRelation (Groupoid.inv (matrixLetter R P c a b m))
        (matrixLetter R P c b a (SyntaxComparison.symm m))

/-- The syntax of `H_poly` is the groupoid quotient by the explicit
matrix relations, closed under composition and inverse. -/
abbrev NormalExpressionGroupoid := CategoryTheory.Quotient (MatrixWordRelation R P c)

/-- On a generator, normalization preserves its entries and all its equations. -/
def matrixRuleNormalization : MatrixRuleVertex R P c ⥤q SyntaxObject P c where
  obj a := normalExpression R P c a.candidate
  map m := m

/-- Evaluation on a free word multiplies letters and inverts negative ones. -/
def matrixWordNormalization : MatrixComparisonWords R P c ⥤ SyntaxObject P c :=
  Quiver.FreeGroupoid.lift (matrixRuleNormalization R P c)

/-- The free-groupoid lift evaluates a positive generator by the original
matrix rule, before any comparison relations are imposed. -/
private theorem matrixWordNormalization_letter (a b : MatrixRuleVertex R P c) (m : a ⟶ b) :
    (matrixWordNormalization R P c).map (matrixLetter R P c a b m) = m := by
  change (Paths.lift (Quiver.Symmetrify.lift (matrixRuleNormalization R P c))).map
    m.toPosPath = m
  exact Paths.lift_toPath _ m.toPos

/-- Evaluation of inverse words uses the inverse of the complete matrix
comparison; this is the groupoid-functor API for Definition 8.5. -/
private theorem matrixWordNormalization_inv {a b : MatrixComparisonWords R P c}
    (f : a ⟶ b) :
    (matrixWordNormalization R P c).map (Groupoid.inv f) =
      Groupoid.inv ((matrixWordNormalization R P c).map f) := by
  simpa only [Groupoid.inv_eq_inv] using (matrixWordNormalization R P c).map_inv f

/-- Identity, product and inverse relations evaluate to their matrix identities. -/
theorem matrixWordRelation_sound (a b : MatrixComparisonWords R P c)
    (f g : a ⟶ b) (h : MatrixWordRelation R P c f g) :
    (matrixWordNormalization R P c).map f = (matrixWordNormalization R P c).map g := by
  cases h with
  | identity a =>
      rw [matrixWordNormalization_letter, (matrixWordNormalization R P c).map_id]
      rfl
  | product a b d m n =>
      rw [(matrixWordNormalization R P c).map_comp,
        matrixWordNormalization_letter, matrixWordNormalization_letter,
        matrixWordNormalization_letter]
      rfl
  | inverse a b m =>
      rw [matrixWordNormalization_inv, matrixWordNormalization_letter,
        matrixWordNormalization_letter]
      rfl

/-- Normalization descends through both free-word cancellation and the three
matrix relations to the coefficient and matrix groupoid of Definition 8.5. -/
def normalExpressionFunctor : NormalExpressionGroupoid R P c ⥤ SyntaxObject P c :=
  CategoryTheory.Quotient.lift (MatrixWordRelation R P c) (matrixWordNormalization R P c)
    (matrixWordRelation_sound R P c)

/-- Reconstruct the one-letter comparison from the complete matrix data. -/
def matrixOneLetter (a b : NormalExpressionGroupoid R P c)
    (m : (normalExpressionFunctor R P c).obj a ⟶ (normalExpressionFunctor R P c).obj b) :
    a ⟶ b :=
  (CategoryTheory.Quotient.functor (MatrixWordRelation R P c)).map
    (matrixLetter R P c a.as.as b.as.as m)

/-- Normalizing the one-letter word returns the original matrix comparison. -/
theorem normalExpressionFunctor_oneLetter (a b : NormalExpressionGroupoid R P c)
    (m : (normalExpressionFunctor R P c).obj a ⟶ (normalExpressionFunctor R P c).obj b) :
    (normalExpressionFunctor R P c).map (matrixOneLetter R P c a b m) = m := by
  exact matrixWordNormalization_letter R P c a.as.as b.as.as m

/-- Induction over comparison words uses the public quotient and path APIs.
The two letter cases distinguish positive generators from their formal inverses. -/
private theorem matrixWords_induction
    (M : ∀ {a b : MatrixComparisonWords R P c}, (a ⟶ b) → Prop)
    (hid : ∀ a, M (𝟙 a))
    (hcomp : ∀ {a b d : MatrixComparisonWords R P c}
      (f : a ⟶ b) (g : b ⟶ d), M f → M g → M (f ≫ g))
    (hletter : ∀ (a b : MatrixRuleVertex R P c) (m : a ⟶ b),
      M (matrixLetter R P c a b m))
    (hinverse : ∀ (a b : MatrixRuleVertex R P c) (m : a ⟶ b),
      M (Groupoid.inv (matrixLetter R P c a b m))) :
    ∀ {a b : MatrixComparisonWords R P c} (f : a ⟶ b), M f := by
  intro a b f
  refine CategoryTheory.Quotient.induction (r :=
    @Quiver.FreeGroupoid.redStep (MatrixRuleVertex R P c) _) (P := M) ?_ f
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

/-- The three defining relations reduce a free comparison word to the letter
for its evaluated matrix. The proof retains every matrix comparison. -/
private theorem matrixWord_oneLetter {a b : MatrixComparisonWords R P c} (f : a ⟶ b) :
    (CategoryTheory.Quotient.functor (MatrixWordRelation R P c)).map
      (matrixLetter R P c a.as b.as ((matrixWordNormalization R P c).map f)) =
    (CategoryTheory.Quotient.functor (MatrixWordRelation R P c)).map f := by
  let Q := CategoryTheory.Quotient.functor (MatrixWordRelation R P c)
  refine matrixWords_induction R P c (M := fun {a b} f =>
    Q.map (matrixLetter R P c a.as b.as ((matrixWordNormalization R P c).map f)) =
      Q.map f) ?_ ?_ ?_ ?_ f
  · intro a
    rw [(matrixWordNormalization R P c).map_id]
    exact CategoryTheory.Quotient.sound _ (MatrixWordRelation.identity a.as)
  · intro a b d f g hf hg
    rw [(matrixWordNormalization R P c).map_comp]
    calc
      Q.map (matrixLetter R P c a.as d.as
          ((matrixWordNormalization R P c).map f ≫ (matrixWordNormalization R P c).map g)) =
          Q.map (matrixLetter R P c a.as b.as ((matrixWordNormalization R P c).map f) ≫
            matrixLetter R P c b.as d.as ((matrixWordNormalization R P c).map g)) :=
        (CategoryTheory.Quotient.sound _ (MatrixWordRelation.product a.as b.as d.as
          ((matrixWordNormalization R P c).map f)
          ((matrixWordNormalization R P c).map g))).symm
      _ = Q.map f ≫ Q.map g := by rw [Q.map_comp, hf, hg]
      _ = Q.map (f ≫ g) := (Q.map_comp f g).symm
  · intro a b m
    rw [matrixWordNormalization_letter]
    rfl
  · intro a b m
    rw [matrixWordNormalization_inv, matrixWordNormalization_letter]
    exact (CategoryTheory.Quotient.sound _ (MatrixWordRelation.inverse a b m)).symm

/-- Every comparison word reduces, using the three specified relations, to
the letter for its matrix product. This is the converse to soundness. -/
theorem oneLetter_normalExpressionFunctor (a b : NormalExpressionGroupoid R P c) (f : a ⟶ b) :
    matrixOneLetter R P c a b ((normalExpressionFunctor R P c).map f) = f := by
  refine CategoryTheory.Quotient.induction (r := MatrixWordRelation R P c)
    (P := fun {a b} f =>
      matrixOneLetter R P c a b ((normalExpressionFunctor R P c).map f) = f) ?_ f
  intro x y g
  exact matrixWord_oneLetter R P c g

/-- The explicit inverse on hom-sets realizes full faithfulness for words. -/
def normalExpressionFullyFaithful : (normalExpressionFunctor R P c).FullyFaithful where
  preimage := fun {a b} => matrixOneLetter R P c a b
  map_preimage := fun {a b} => normalExpressionFunctor_oneLetter R P c a b
  preimage_map := fun {a b} => oneLetter_normalExpressionFunctor R P c a b

/-- Object normalization and the one-letter reconstruction give the
Definition 8.5 equivalence between the presented and normal-form groupoids. -/
theorem normalExpressionFunctor_isEquivalence : (normalExpressionFunctor R P c).IsEquivalence where
  faithful := (normalExpressionFullyFaithful R P c).faithful
  full := (normalExpressionFullyFaithful R P c).full
  essSurj := Functor.essSurj_of_surj (F := normalExpressionFunctor R P c) (by
    intro A
    obtain ⟨a, h⟩ := (normalExpression_bijective R P c).surjective A
    exact ⟨⟨⟨⟨a⟩⟩⟩, h⟩)

/-- Theorem 8.6 evaluates the presented rule groupoid at the independent
natural maps on all coefficient algebras, including every comparison word. -/
def normalPolynomialEvaluation : NormalExpressionGroupoid R P c ⥤ SemanticObject P c :=
  normalExpressionFunctor R P c ⋙ evaluation P c

/-- Completeness of the actual `H_poly` rule evaluator follows from word
normalization and extraction of coefficients from the independent semantics. -/
theorem normalPolynomialEvaluation_isEquivalence :
    (normalPolynomialEvaluation R P c).IsEquivalence := by
  letI := normalExpressionFunctor_isEquivalence R P c
  letI := evaluation_isEquivalence P c
  exact Functor.isEquivalence_trans _ _

end SHIGURE.ConstrainedChanges.PolynomialCandidates
