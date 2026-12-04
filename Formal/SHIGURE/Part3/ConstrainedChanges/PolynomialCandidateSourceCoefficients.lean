import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleCoefficientCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceRuleComparisons

/-! # Coefficient transport on the full original named diagram -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R R' T : Type u}
variable [CommRing k] [CommRing R] [CommRing R'] [CommRing T]
variable {S : NamedSource V k}
variable (I : S.Interpreted) (c : k →+* R) (f : R →+* R')

private abbrev restrictCoefficient [Algebra R' T] : Algebra R T :=
  ((algebraMap R' T).comp f).toAlgebra

/-- A coefficient-changed candidate evaluated on a test algebra is the same
full original named model as the restricted-scalar evaluation. -/
theorem modelAt_coefficientChange [Algebra R' T]
    (A : SemanticObject I.generator.presentation c) (v : Fin V.vertexCount) :
    I.modelAt (f.comp c) ((semanticBaseChange f I.generator.presentation c).obj A) v T =
    (letI : Algebra R T := restrictCoefficient f
     I.modelAt c A v T) := by
  rfl

/-- The actual changed rule evaluates to the full original named model
over the restricted test algebra. -/
theorem actualModelAt_coefficientChange [Algebra R' T]
    (x : SyntaxGroupoid (PolynomialRules.presentation I.generator.presentation c)) (v : Fin V.vertexCount) :
    I.modelAt (f.comp c)
      ((PolynomialRules.actualEvaluation I.generator.presentation (f.comp c)).obj
        ((PolynomialRules.changeWords I.generator.presentation c f).obj x)) v T =
    (letI : Algebra R T := restrictCoefficient f
     I.modelAt c ((PolynomialRules.actualEvaluation I.generator.presentation c).obj x) v T) := by
  let read := fun A : SemanticObject I.generator.presentation (f.comp c) => I.modelAt (f.comp c) A v T
  exact (congrArg read (PolynomialRules.changedEvaluation_eq I.generator.presentation c f x)).trans
    (I.modelAt_coefficientChange (T := T) c f _ v)

private theorem component_coefficientChange [Algebra R' T]
    (A : SemanticObject I.generator.presentation c) (g : Fin V.generatorCount)
    (s : V.PartISort (V.source g)) (x : V.partICarrier (V.source g) T s) :
    partIState g ((semanticBaseChange f I.generator.presentation c).obj A).val s x =
      (letI : Algebra R T := restrictCoefficient f
       partIState g A.val s x) := by
  cases s <;> rfl

/-- Every component of the full named word map commutes with restriction
to the test algebra. -/
theorem wordStructureMap_coefficientChange [Algebra R' T]
    (A : SemanticObject I.generator.presentation c) {a b : Fin V.vertexCount} (p : V.Word a b) :
    (I.wordStructureMap (f.comp c) ((semanticBaseChange f I.generator.presentation c).obj A)
      (T := T) p).onSort =
    (letI : Algebra R T := restrictCoefficient f
     I.wordStructureMap c A (T := T) p).onSort := by
  letI : Algebra R T := restrictCoefficient f
  rw [I.wordStructureMap_onSort, I.wordStructureMap_onSort]
  induction p with
  | nil => rfl
  | snoc g p ih =>
    funext s x
    simp only [wordCarrierMap]
    rw [congrFun (congrFun ih s) x]
    exact component_coefficientChange I c f A g ((I.wordInterpretation p).onSort s)
      (I.wordCarrierMap c A p s x)

/-- The actual changed rule's entire named-model state map has the same
carrier functions as the original rule. -/
theorem actualWordModelHom_coefficientChange [Algebra R' T]
    (x : SyntaxGroupoid (PolynomialRules.presentation I.generator.presentation c))
    {a b : Fin V.vertexCount} (p : V.Word a b) :
    (I.actualWordModelHom (f.comp c) ((PolynomialRules.changeWords I.generator.presentation c f).obj x)
      T p).hom.onSort =
    (letI : Algebra R T := restrictCoefficient f
     I.actualWordModelHom c x T p).hom.onSort := by
  let read : SemanticObject I.generator.presentation (f.comp c) →
      (s : V.PartISort a) → V.partICarrier a T s →
        V.partICarrier b T ((I.wordInterpretation p).onSort s) :=
    fun A => (I.wordStructureMap (f.comp c) A (T := T) p).onSort
  have same := congrArg read (PolynomialRules.changedEvaluation_eq I.generator.presentation c f x)
  exact same.trans (I.wordStructureMap_coefficientChange (T := T) c f
    ((PolynomialRules.actualEvaluation I.generator.presentation c).obj x) p)

/-- The comparison on the actual original word's pullback, obtained by
pulling back the coefficient comparison of full named target models. -/
def actualWordPullbackCoefficientIso [Algebra R' T]
    (x : SyntaxGroupoid (PolynomialRules.presentation I.generator.presentation c))
    {a b : Fin V.vertexCount} (p : V.Word a b) :
    (I.wordInterpretation p).pullbackModel
      (I.modelAt (f.comp c)
        ((PolynomialRules.actualEvaluation I.generator.presentation (f.comp c)).obj
          ((PolynomialRules.changeWords I.generator.presentation c f).obj x)) b T) ≅
    (I.wordInterpretation p).pullbackModel
      (letI : Algebra R T := restrictCoefficient f
       I.modelAt c ((PolynomialRules.actualEvaluation I.generator.presentation c).obj x) b T) :=
  (I.wordInterpretation p).pullback.mapIso (eqToIso (I.actualModelAt_coefficientChange (T := T) c f x b))

private theorem modelTransport_onSort {Q : Theory} {A B : SHIGURE.Model Q}
    (h : A = B) (s : Q.signature.SortType) :
    HEq ((eqToHom h : A ⟶ B).hom.onSort s) (id : A.obj.carrier s → A.obj.carrier s) := by
  cases h
  rfl

/-- The coefficient comparison intertwines the full changed named state
morphism with the original named morphism into its genuine pullback. -/
theorem actualWordPullbackCoefficientIso_square [Algebra R' T]
    (x : SyntaxGroupoid (PolynomialRules.presentation I.generator.presentation c))
    {a b : Fin V.vertexCount} (p : V.Word a b) :
    let F := PolynomialRules.changeWords I.generator.presentation c f
    let source := eqToIso (I.actualModelAt_coefficientChange (T := T) c f x a)
    I.actualWordModelHom (f.comp c) (F.obj x) T p ≫
        (I.actualWordPullbackCoefficientIso (T := T) c f x p).hom =
      source.hom ≫ (letI : Algebra R T := restrictCoefficient f
        I.actualWordModelHom c x T p) := by
  apply Model.hom_ext
  intro s w
  have ha := modelTransport_onSort (I.actualModelAt_coefficientChange (T := T) c f x a) s
  have hb := modelTransport_onSort
    (congrArg (I.wordInterpretation p).pullbackModel
      (I.actualModelAt_coefficientChange (T := T) c f x b)) s
  have source := congrFun (eq_of_heq ha) w
  have target := eq_of_heq hb
  change ((I.wordInterpretation p).pullback.map
      (eqToHom (I.actualModelAt_coefficientChange (T := T) c f x b))).hom.onSort s
      ((I.actualWordModelHom (f.comp c)
        ((PolynomialRules.changeWords I.generator.presentation c f).obj x) T p).hom.onSort s w) =
    (letI : Algebra R T := restrictCoefficient f
     (I.actualWordModelHom c x T p).hom.onSort s)
      ((eqToHom (I.actualModelAt_coefficientChange (T := T) c f x a)).hom.onSort s w)
  rw [eqToHom_map]
  simpa only [target, source, id_eq] using
    congrFun (congrFun (I.actualWordModelHom_coefficientChange (T := T) c f x p) s) w

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted
