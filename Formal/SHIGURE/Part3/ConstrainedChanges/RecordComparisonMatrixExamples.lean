import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearBasisIsomorphisms
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisMatrixExamples
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-! # Rank-two comparison-word normal forms and nonflat coefficient change

The all-matrix generators are tested on the original rank-two GL matrices and
their independent all-algebra natural linear isomorphisms. The existing
noncommuting upper/lower bases are reused. Collapsing the upper comparison to
identity is an explicitly unsound extra relation. Coefficient transport is
the actual entrywise GL homomorphism, including the map from integers to
integers modulo two.

## Implementation notes

The nullary rule supplies the single object of this comparison-word test. It
does not encode or claim object-generation completeness of Hpoly. The actual
comparison graph contains all GL elements, and the source of full
faithfulness is the previously proved generating-relation normal form.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.RecordComparisonMatrixExamples

open CategoryTheory PolynomialRealizations
open PolynomialRealizations.PolynomialBasisMatrixExamples

/-- A nullary shape supplies the one original object for the comparison-word
test; all of its comparisons remain independent GL parameters. -/
def matrixShape : RuleShape.{0} where
  TypeName := PUnit
  outputType := PUnit.unit
  Rule := PUnit
  arity _ := 0
  inputType _ i := Fin.elim0 i
  resultType _ := PUnit.unit

/-- The original record groupoid is mathlib's single-object groupoid of all
rank-two GL matrices, with its actual matrix-product composition. -/
def matrixRules (R : Type u) [CommRing R] : RuleData matrixShape where
  Data _ := SingleObj (Matrix.GeneralLinearGroup (Fin 2) R)
  Parameter _ := PUnit
  domain _ := Set.univ
  interpret _ _ := SingleObj.star _

/-- Expose the actual independent GL groupoid through the RuleData projection. -/
instance matrixRulesGroupoid (R : Type u) [CommRing R] :
    Groupoid.{u} ((matrixRules R).Data matrixShape.outputType) :=
  inferInstanceAs (Groupoid (SingleObj (Matrix.GeneralLinearGroup (Fin 2) R)))

/-- The nullary constructor evaluates at the unique original GL object. -/
def matrixCandidate (R : Type u) [CommRing R] : RuleCandidate (matrixRules R) PUnit.unit :=
  ⟨.app PUnit.unit PUnit.unit (fun i => Fin.elim0 i), ⟨SingleObj.star _,
    .app (R := matrixRules R) PUnit.unit PUnit.unit
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (Set.mem_univ _)⟩⟩

/-- The candidate's actual vertex in the existing free groupoid. -/
def matrixVertex (R : Type u) [CommRing R] :
    FreeRuleGroupoid (RuleComparisonGraph.recordArrows (matrixRules R)) :=
  (Quiver.FreeGroupoid.of (RuleVertex (RuleComparisonGraph.recordArrows (matrixRules R)))).obj
    ⟨matrixCandidate R⟩

/-- An arbitrary GL comparison as one positive free comparison generator. -/
def matrixWord {R : Type u} [CommRing R] (G : Matrix.GeneralLinearGroup (Fin 2) R) :
    matrixVertex R ⟶ matrixVertex R :=
  recordComparisonWord (matrixRules R) (matrixVertex R) (matrixVertex R) G

/-- The same candidate in the actual id/product/inverse quotient presentation. -/
def matrixSyntaxVertex (R : Type u) [CommRing R] :
    SyntaxGroupoid (recordComparisonPresentation (matrixRules R)) :=
  (CategoryTheory.Quotient.functor (RecordComparisonRelation (matrixRules R))).obj
    (matrixVertex R)

/-- The quotient arrow of an arbitrary original invertible matrix. -/
def matrixComparison {R : Type u} [CommRing R]
    (G : Matrix.GeneralLinearGroup (Fin 2) R) :
    matrixSyntaxVertex R ⟶ matrixSyntaxVertex R :=
  (CategoryTheory.Quotient.functor (RecordComparisonRelation (matrixRules R))).map (matrixWord G)

/-- Whole evaluation of the quotient generator recovers its original GL element. -/
theorem matrixComparison_evaluation {R : Type u} [CommRing R]
    (G : Matrix.GeneralLinearGroup (Fin 2) R) :
    (recordComparisonEvaluation (matrixRules R)).map (matrixComparison G) = G :=
  recordComparisonEvaluation_generator (matrixRules R) _ _ G

/-- The positive product relation has the actual forward-map matrix order. -/
theorem matrixComparison_comp {R : Type u} [CommRing R]
    (G K : Matrix.GeneralLinearGroup (Fin 2) R) :
    matrixComparison G ≫ matrixComparison K = matrixComparison (K * G) := by
  exact ((CategoryTheory.Quotient.functor
    (RecordComparisonRelation (matrixRules R))).map_comp (matrixWord G) (matrixWord K)).symm.trans
      (CategoryTheory.Quotient.sound (RecordComparisonRelation (matrixRules R))
        (RecordComparisonRelation.composition (R := matrixRules R)
          (x := matrixVertex R) (y := matrixVertex R) (z := matrixVertex R) G K))

/-- The formal inverse has the normal form labelled by the original inverse matrix. -/
theorem matrixComparison_inverse {R : Type u} [CommRing R]
    (G : Matrix.GeneralLinearGroup (Fin 2) R) :
    Groupoid.inv (matrixComparison G) = matrixComparison G⁻¹ := by
  have equation := CategoryTheory.Quotient.sound (RecordComparisonRelation (matrixRules R))
    (RecordComparisonRelation.inverse (x := matrixVertex R) (y := matrixVertex R) G)
  change (CategoryTheory.Quotient.functor (RecordComparisonRelation (matrixRules R))).map
      (Groupoid.inv (matrixWord G)) =
    (CategoryTheory.Quotient.functor (RecordComparisonRelation (matrixRules R))).map
      (matrixWord G⁻¹) at equation
  simpa only [Groupoid.inv_eq_inv, CategoryTheory.Functor.map_inv] using equation

/-- The independently known noncommuting matrices remain different words
after the actual comparison relations are imposed. -/
theorem upper_lower_words_ne :
    matrixComparison upper ≫ matrixComparison lower ≠
      matrixComparison lower ≫ matrixComparison upper := by
  intro equal
  have matrices := congrArg (fun a : matrixSyntaxVertex ℤ ⟶ matrixSyntaxVertex ℤ =>
    (recordComparisonEvaluation (matrixRules ℤ)).map a) equal
  change (recordComparisonEvaluation (matrixRules ℤ)).map
      (matrixComparison upper ≫ matrixComparison lower) =
    (recordComparisonEvaluation (matrixRules ℤ)).map
      (matrixComparison lower ≫ matrixComparison upper) at matrices
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, matrixComparison_evaluation,
    matrixComparison_evaluation] at matrices
  exact bases_do_not_commute matrices.symm

/-- Constant bases identify the one-sort GL carrier with the existing
all-sort polynomial-basis carrier, keeping the ring universe arbitrary. -/
def matrixBasisFamilyEquiv (R : Type u) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 2) R ≃
      PolynomialBasisFamily R (fun _ : ULift.{u} PUnit => 2) where
  toFun G _ := G
  invFun G := G ⟨PUnit.unit⟩
  left_inv _ := rfl
  right_inv G := by
    funext s
    cases s with
    | up s => cases s; rfl

/-- All quotient comparison words correspond to all independently supplied
all-algebra rank-two natural linear isomorphisms, with both inverse families
recovered by the existing native GL classification. -/
def matrixWordNaturalIsoEquiv (R : Type u) [CommRing R] :
    (matrixSyntaxVertex R ⟶ matrixSyntaxVertex R) ≃
      NaturalLinearStateIso R (fun _ : ULift.{u} PUnit => 2) :=
  (recordComparisonHomEquiv (matrixRules R) (matrixSyntaxVertex R) (matrixSyntaxVertex R)).trans
    ((matrixBasisFamilyEquiv R).trans naturalLinearStateIsoEquiv.symm)

/-- Whole recovery includes the independent forward and inverse natural
families at every algebra, rather than just the original matrix entries. -/
theorem matrixWordNaturalIsoEquiv_recovery (R : Type u) [CommRing R]
    (a : NaturalLinearStateIso R (fun _ : ULift.{u} PUnit => 2)) :
    matrixWordNaturalIsoEquiv R ((matrixWordNaturalIsoEquiv R).symm a) = a :=
  (matrixWordNaturalIsoEquiv R).apply_symm_apply a

/-- Recovery therefore retains every original test-algebra carrier map. -/
theorem matrixWordNaturalIsoEquiv_recovery_app (R : Type u) [CommRing R]
    (a : NaturalLinearStateIso R (fun _ : ULift.{u} PUnit => 2))
    (U : Type u) [CommRing U] [Algebra R U] (x : Fin 2 → U) :
    (matrixWordNaturalIsoEquiv R ((matrixWordNaturalIsoEquiv R).symm a)).hom.app U
      ⟨PUnit.unit⟩ x = a.hom.app U ⟨PUnit.unit⟩ x :=
  congrArg (fun b : NaturalLinearStateIso R (fun _ : ULift.{u} PUnit => 2) =>
    b.hom.app U ⟨PUnit.unit⟩ x) (matrixWordNaturalIsoEquiv_recovery R a)

/-- A deliberately incorrect extra relation collapses the actual upper
matrix loop while retaining all valid comparison relations. -/
inductive WrongMatrixIdentityRelation :
    HomRel (FreeRuleGroupoid (RuleComparisonGraph.recordArrows (matrixRules ℤ)))
  | valid {x y} {f g : x ⟶ y} (h : RecordComparisonRelation (matrixRules ℤ) f g) :
      WrongMatrixIdentityRelation f g
  | collapse : WrongMatrixIdentityRelation (matrixWord upper) (𝟙 (matrixVertex ℤ))

/-- The same actual primitive records and comparison graph with the wrong
extra identity relation; only its specified relation family is changed. -/
def wrongMatrixIdentityPresentation : RulePresentation (matrixRules ℤ) where
  graph := RuleComparisonGraph.recordArrows (matrixRules ℤ)
  relation := WrongMatrixIdentityRelation

/-- The upper matrix has a nonzero off-diagonal entry, so collapsing it to
identity fails the original record-comparison relation-soundness predicate. -/
theorem wrongMatrixIdentity_not_relationsSound : ¬ RelationsSound wrongMatrixIdentityPresentation := by
  intro sound
  have bad := sound (matrixVertex ℤ) (matrixVertex ℤ) (matrixWord upper)
    (𝟙 (matrixVertex ℤ)) WrongMatrixIdentityRelation.collapse
  change (RuleComparisonGraph.recordArrows (matrixRules ℤ)).freeEvaluation.map
      (recordComparisonWord (matrixRules ℤ) (matrixVertex ℤ) (matrixVertex ℤ) upper) =
    (RuleComparisonGraph.recordArrows (matrixRules ℤ)).freeEvaluation.map (𝟙 (matrixVertex ℤ)) at bad
  rw [recordComparisonWord_evaluation, CategoryTheory.Functor.map_id] at bad
  have entry := congrArg (fun G : Matrix.GeneralLinearGroup (Fin 2) ℤ => G 0 1) bad
  exact (by decide : (1 : ℤ) ≠ 0) entry

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Primitive coefficient change retains the single object and nullary
constructor of this comparison test. -/
def matrixRuleMap (_f : R →+* S) : RuleMap (matrixRules R) (matrixRules S) where
  onData _ _ := SingleObj.star _
  onParameter _ _ := PUnit.unit
  domain_mem _ _ := Set.mem_univ _
  interpret_comm _ _ := rfl

/-- The primitive map of comparison generators is the existing entrywise
GL ring homomorphism, including all inverse matrices. -/
def matrixGeneratorMap (f : R →+* S) :
    RuleComparisonMap (matrixRuleMap f) (RuleComparisonGraph.recordArrows (matrixRules R))
      (RuleComparisonGraph.recordArrows (matrixRules S)) where
  onGenerator a := Matrix.GeneralLinearGroup.map f a

/-- The same independent ring action on the original record groupoids. -/
def matrixRecordFunctor (f : R →+* S) :
    (matrixRules R).Data matrixShape.outputType ⥤
      (matrixRules S).Data matrixShape.outputType :=
  (Matrix.GeneralLinearGroup.map f).toFunctor

/-- The record functor retains the primitive rule's original object action. -/
theorem matrixRecordFunctor_objects (f : R →+* S)
    (x : (matrixRules R).Data matrixShape.outputType) :
    (matrixRecordFunctor f).obj x = (matrixRuleMap f).onData matrixShape.outputType x :=
  @Subsingleton.elim (SingleObj (Matrix.GeneralLinearGroup (Fin 2) S)) inferInstance _ _

/-- Transporting the endpoints of the same actual GL matrix commutes with
that matrix. Explicit endpoints prevent the constant Hom type from hiding
the single-object category when this is applied through RuleData. -/
private theorem matrix_cast_square
    {x y x' y' : SingleObj (Matrix.GeneralLinearGroup (Fin 2) S)}
    (p : x = x') (q : y = y') (G : Matrix.GeneralLinearGroup (Fin 2) S) :
    (show x ⟶ y from G) ≫ eqToHom q = eqToHom p ≫ (show x' ⟶ y' from G) := by
  cases p
  cases q
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Generator meanings commute with the original entrywise coefficient
action; no relation-preservation or naturality conclusion is an input. -/
theorem matrixGeneratorMap_sound (f : R →+* S) :
    GeneratorTransportSound (matrixGeneratorMap f) (matrixRecordFunctor f)
      (matrixRecordFunctor_objects f) := by
  intro x y a
  exact matrix_cast_square (S := S)
    ((matrixRecordFunctor_objects f x.eval).trans ((matrixRuleMap f).eval_candidate x).symm)
    ((matrixRecordFunctor_objects f y.eval).trans ((matrixRuleMap f).eval_candidate y).symm)
    (Matrix.GeneralLinearGroup.map f a)

/-- Actual quotient-syntax coefficient change, generated from the raw rule
and all-matrix generator action and proved to preserve its relations. -/
def matrixSyntaxTransport (f : R →+* S) :
    SyntaxGroupoid (recordComparisonPresentation (matrixRules R)) ⥤
      SyntaxGroupoid (recordComparisonPresentation (matrixRules S)) :=
  recordComparisonSyntaxTransport (matrixRuleMap f) (matrixGeneratorMap f)
    (matrixRecordFunctor f) (matrixRecordFunctor_objects f) (matrixGeneratorMap_sound f)

/-- Evaluating the actual transported syntax generator gives the whole
entrywise transported GL element, with no chosen endpoint identification. -/
theorem matrixSyntaxTransport_generator_evaluation (f : R →+* S)
    (G : Matrix.GeneralLinearGroup (Fin 2) R) :
    (recordComparisonEvaluation (matrixRules S)).map
      ((matrixSyntaxTransport f).map (matrixComparison G)) = Matrix.GeneralLinearGroup.map f G := by
  have normal := recordComparisonSyntaxTransport_generator (matrixRuleMap f) (matrixGeneratorMap f)
    (matrixRecordFunctor f) (matrixRecordFunctor_objects f) (matrixGeneratorMap_sound f)
    (matrixVertex R) (matrixVertex R) G
  exact (congrArg (recordComparisonEvaluation (matrixRules S)).map normal).trans
    (recordComparisonEvaluation_generator (matrixRules S) _ _ (Matrix.GeneralLinearGroup.map f G))

/-- The integer-to-mod-two map is the concrete nonflat coefficient test. -/
def integerModTwo : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

/-- The noncommuting integer two-generator word transports and evaluates to
its original full matrix product with entries reduced modulo two. -/
theorem integerModTwo_product_evaluation :
    (recordComparisonEvaluation (matrixRules (ZMod 2))).map
      ((matrixSyntaxTransport integerModTwo).map
        (matrixComparison upper ≫ matrixComparison lower)) =
      Matrix.GeneralLinearGroup.map integerModTwo (lower * upper) := by
  rw [matrixComparison_comp]
  exact matrixSyntaxTransport_generator_evaluation integerModTwo (lower * upper)

/-- Even when a coefficient vanishes, product/inverse comparison normal
forms remain preserved by the actual syntax coefficient-change functor. -/
theorem integerModTwo_word_normalForm
    (a : matrixVertex ℤ ⟶ matrixVertex ℤ) :
    (matrixSyntaxTransport integerModTwo).map
        ((CategoryTheory.Quotient.functor (RecordComparisonRelation (matrixRules ℤ))).map a) =
      (matrixSyntaxTransport integerModTwo).map
        ((CategoryTheory.Quotient.functor (RecordComparisonRelation (matrixRules ℤ))).map
          (recordComparisonWord (matrixRules ℤ) _ _
            ((RuleComparisonGraph.recordArrows (matrixRules ℤ)).freeEvaluation.map a))) :=
  congrArg (matrixSyntaxTransport integerModTwo).map
    (recordComparisonWord_normalForm (matrixRules ℤ) a)

/-- The concrete coefficient map kills two, so this gate does not presume
injectivity of the ring map when transporting its comparison relations. -/
theorem integerModTwo_two : integerModTwo 2 = 0 := by decide

end SHIGURE.ConstrainedChanges.RecordComparisonMatrixExamples
