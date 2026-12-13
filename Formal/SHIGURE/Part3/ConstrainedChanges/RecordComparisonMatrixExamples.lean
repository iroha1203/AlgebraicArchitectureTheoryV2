import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisMatrixExamples
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedContextFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialMixedTerminalExamples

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

open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedFixture

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals PolynomialMixedTerminalExamples SetTotalIsoExamples

/-- Exactly two original vertex labels and the single false-to-true generator. -/
abbrev shape : FiniteDiagramPresentation.{0} where
  Vertex := Bool
  quiver := ⟨fun a b => Subtype (fun _ : Unit => a = false ∧ b = true)⟩
  vertexFinite := inferInstance
  generatorFinite := by
    change Finite (Σ a : Bool, Σ b : Bool, Subtype (fun _ : Unit => a = false ∧ b = true))
    infer_instance
  RelationName := Empty
  relationFinite := inferInstance
  source r := nomatch r
  target r := nomatch r
  left r := nomatch r
  right r := nomatch r

/-- The one original diagram generator; no new edge state is stored here. -/
def edge : shape.Edge := ⟨false, true, ⟨(), rfl, rfl⟩⟩

/-- The original empty required-Law family in the actual-equation interface. -/
private def equations : Empty → ActualPolynomialEquation booleanTheory.signature :=
  fun e => nomatch e

/-- An empty Law function changes only the typed presentation of the original Boolean theory. -/
private def lawView (laws : Empty → Law booleanTheory.signature) : Theory :=
  ⟨booleanTheory.signature, Empty, laws⟩

/-- The original Boolean vocabulary supplies empty relations at every Law view. -/
private instance lawViewRelationEmpty (laws : Empty → Law booleanTheory.signature) :
    IsEmpty (lawView laws).signature.Rel := by
  change IsEmpty booleanTheory.signature.Rel
  exact booleanRelationEmpty

/-- The same original Boolean vocabulary supplies empty partial operations at every Law view. -/
private instance lawViewPartialEmpty (laws : Empty → Law booleanTheory.signature) :
    IsEmpty (lawView laws).signature.Partial := by
  change IsEmpty booleanTheory.signature.Partial
  exact booleanPartialEmpty

/-- Retype the original whole natural structure, retaining every actual primitive datum. -/
private def modelView (laws : Empty → Law booleanTheory.signature) :
    NaturalModel ℤ (lawView laws) (fun _ => 1) :=
  ⟨(booleanNaturalModel ℤ).val, fun _ _ _ l => nomatch l⟩

/-- The empty Law presentation is equal to the original whole Law function. -/
private theorem laws_eq_original (laws : Empty → Law booleanTheory.signature) :
    laws = booleanTheory.law := by
  funext l
  exact nomatch l

/-- Whole equality transport retains the original interpretation, including all derivation trees. -/
private def interpretationView (laws : Empty → Law booleanTheory.signature)
    (i : Interpretation booleanTheory booleanTheory) : Interpretation (lawView laws) (lawView laws) :=
  cast (congrArg (fun L : Empty → Law booleanTheory.signature =>
    Interpretation (lawView L) (lawView L)) (laws_eq_original laws).symm) i

/-- Retype the same complete original raw H; no preservation proof or scalar family is reconstructed. -/
private def changeView (laws : Empty → Law booleanTheory.signature)
    (i : Interpretation booleanTheory booleanTheory)
    (H : NaturalLinearPrimitiveChange i (booleanNaturalModel ℤ) (booleanNaturalModel ℤ)) :
    NaturalLinearPrimitiveChange (interpretationView laws i) (modelView laws) (modelView laws) :=
  cast (congrArg (fun L : Empty → Law booleanTheory.signature =>
    NaturalLinearPrimitiveChange (interpretationView L i) (modelView L) (modelView L))
      (laws_eq_original laws).symm) H

/-- The same original raw state gives a whole native Arrow at either empty-Law presentation. -/
private def arrowView (laws : Empty → Law booleanTheory.signature)
    (i : Interpretation booleanTheory booleanTheory)
    (H : NaturalLinearPrimitiveChange i (booleanNaturalModel ℤ) (booleanNaturalModel ℤ)) :
    Arrow (TotalCategory (polynomialTotalSemantics ℤ)) := by
  let T : PolynomialTheory :=
    ⟨lawView laws, inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩
  letI : IsEmpty T.obj.signature.Rel := by
    change IsEmpty booleanTheory.signature.Rel
    exact booleanRelationEmpty
  letI : IsEmpty T.obj.signature.Partial := by
    change IsEmpty booleanTheory.signature.Partial
    exact booleanPartialEmpty
  let A : NaturalModels ℤ T.obj := ⟨fun _ => 1, modelView laws⟩
  exact Arrow.mk (T := TotalCategory (polynomialTotalSemantics ℤ))
    (show (⟨T, A⟩ : TotalCategory (polynomialTotalSemantics ℤ)) ⟶ ⟨T, A⟩ from
      ⟨ObjectProperty.homMk (Theory.ofInterpretation (interpretationView laws i)),
        (naturalChangeHomEquiv (interpretationView laws i) (modelView laws) (modelView laws)).toFun
          (changeView laws i H)⟩)

/-- false selects the existing swap; true selects the existing identity translation. -/
def originalInterpretation : Bool → Interpretation booleanTheory booleanTheory
  | false => swapInterpretation
  | true => Interpretation.identity booleanTheory

/-- Select the exact raw H already used in positiveChange and negativeChange. -/
def originalState (index : Bool) :
    NaturalLinearPrimitiveChange (originalInterpretation index)
      (booleanNaturalModel ℤ) (booleanNaturalModel ℤ) :=
  match index with
  | false => scalarChange swapInterpretation (1 : ℤ)
  | true => scalarChange (Interpretation.identity booleanTheory) (-1 : ℤ)

/-- Only the original edge interpretation varies; shape, rank and model vocabulary stay fixed. -/
abbrev spec (index : Bool) : PolynomialDiagramSpec ℤ where
  shape := shape
  signature _ := booleanTheory.signature
  sortFinite _ := inferInstanceAs (Finite Bool)
  totalFinite _ := inferInstanceAs (Finite Empty)
  quantityFinite _ := inferInstanceAs (Finite Empty)
  relationEmpty _ := inferInstanceAs (IsEmpty Empty)
  partialEmpty _ := inferInstanceAs (IsEmpty Empty)
  LawName _ := Empty
  lawFinite _ := inferInstance
  equation _ := equations
  rank _ := fun _ => 1
  degree _ := {
    total := fun f => by change Empty at f; exact nomatch f
    quantity := fun q => by change Empty at q; exact nomatch q }
  interpretation _ := interpretationView (fun l => (equations l).toLaw) (originalInterpretation index)
  relationTyping r := by
    change Empty at r
    exact nomatch r
  sharedSorts _ := ∅
  sharedRanks _ _ h := False.elim h
  FixedBlock := Empty
  fixedBlockFinite := inferInstance
  fixedVertex f := nomatch f
  fixedSignature f := nomatch f
  fixedNames f := nomatch f
  fixedRank f := nomatch f
  fixedRanks f := nomatch f
  fixedData f := nomatch f
  InverseName := Empty
  inverseFinite := inferInstance
  inverseMark f := nomatch f
  Parameter := Empty
  parameterFinite := inferInstance
  parameterVertex p := nomatch p
  parameterSort p := nomatch p
  EquationName := Empty
  equationFinite := inferInstance
  UnitName := Empty
  unitFinite := inferInstance
  extraEquation e := nomatch e
  unitValue e := nomatch e

/-- Independent semantic data reuse the original whole model and exact original all-algebra H. -/
def diagram (index : Bool) : SemanticDiagram (spec index) ℤ where
  models _ := modelView (fun l => (equations l).toLaw)
  bounds _ := by
    constructor
    · intro f
      change Empty at f
      exact nomatch f
    · intro q
      change Empty at q
      exact nomatch q
  edge _ := changeView (fun l => (equations l).toLaw) (originalInterpretation index) (originalState index)
  shared _ := by
    intro K inst alg s hs
    change False at hs
    exact False.elim hs
  parameters p := by
    change Empty at p
    exact nomatch p
  relations r := by
    change Empty at r
    exact nomatch r
  fixed f := by
    change Empty at f
    exact nomatch f
  equations e := by
    change Empty at e
    exact nomatch e
  units e := by
    change Empty at e
    exact nomatch e

/-- The reference whole arrows are the existing mixed fixtures themselves. -/
def referenceArrow : Bool → Arrow (TotalCategory (polynomialTotalSemantics ℤ))
  | false => Arrow.mk positiveChange
  | true => Arrow.mk negativeChange

/-- Empty equation retyping is an equality of the original Law functions, not a new semantic model. -/
private theorem equation_laws_eq :
    (fun l : Empty => (equations l).toLaw) = booleanTheory.law :=
  laws_eq_original _

/-- The actual finite-diagram edge, with its endpoints, is the same original whole mixed Arrow. -/
theorem diagramEdge_readout (index : Bool) :
    Arrow.mk (T := TotalCategory (polynomialTotalSemantics ℤ)) (diagramTotalChange (diagram index) edge) =
      referenceArrow index := by
  change arrowView (fun l => (equations l).toLaw) (originalInterpretation index) (originalState index) = _
  calc
    _ = arrowView booleanTheory.law (originalInterpretation index) (originalState index) :=
      congrArg (fun laws => arrowView laws (originalInterpretation index) (originalState index)) equation_laws_eq
    _ = referenceArrow index := by cases index <;> rfl

/-- Both original vertices retain the same existing Boolean whole native model. -/
theorem diagramVertex_readout (index v : Bool) :
    diagramTotalModel (diagram index) v = booleanNaturalTotal ℤ := by
  cases index <;> cases v
  · exact congrArg (fun a : Arrow (TotalCategory (polynomialTotalSemantics ℤ)) => a.left) (diagramEdge_readout false)
  · exact congrArg (fun a : Arrow (TotalCategory (polynomialTotalSemantics ℤ)) => a.right) (diagramEdge_readout false)
  · exact congrArg (fun a : Arrow (TotalCategory (polynomialTotalSemantics ℤ)) => a.left) (diagramEdge_readout true)
  · exact congrArg (fun a : Arrow (TotalCategory (polynomialTotalSemantics ℤ)) => a.right) (diagramEdge_readout true)

/-- Project the whole Arrow equality only after its native endpoints have been fixed. -/
private theorem wholeArrow_hom_heq {C : Type*} [Category* C] {a b : Arrow C} (same : a = b) :
    HEq a.hom b.hom := by
  cases same
  rfl

/-- The source-index edge is exactly the existing swap/+1 total Hom. -/
theorem positive_edge_readout : HEq (diagramTotalChange (diagram false) edge) positiveChange :=
  wholeArrow_hom_heq (diagramEdge_readout false)

/-- The target-index edge is exactly the existing identity with scalar -1 total Hom. -/
theorem negative_edge_readout : HEq (diagramTotalChange (diagram true) edge) negativeChange :=
  wholeArrow_hom_heq (diagramEdge_readout true)

/-- Whole Arrow conjugation recovers the same complete source Iso after endpoint retyping. -/
private theorem arrowIso_source_recovery {C : Type*} [Category* C] {a a' b b' : Arrow C}
    (ea : a = a') (eb : b = b') (e : a' ≅ b') :
    (eqToIso (congrArg (fun a : Arrow C => a.left) ea)).symm ≪≫
      Comma.leftIso (eqToIso ea ≪≫ e ≪≫ (eqToIso eb).symm) ≪≫
        eqToIso (congrArg (fun a : Arrow C => a.left) eb) = Comma.leftIso e := by
  cases ea
  cases eb
  simp

/-- The same whole Arrow conjugation retains the complete target Iso, including its inverse. -/
private theorem arrowIso_target_recovery {C : Type*} [Category* C] {a a' b b' : Arrow C}
    (ea : a = a') (eb : b = b') (e : a' ≅ b') :
    (eqToIso (congrArg (fun a : Arrow C => a.right) ea)).symm ≪≫
      Comma.rightIso (eqToIso ea ≪≫ e ≪≫ (eqToIso eb).symm) ≪≫
        eqToIso (congrArg (fun a : Arrow C => a.right) eb) = Comma.rightIso e := by
  cases ea
  cases eb
  simp

/-- Conjugate the existing complete mixed comparison only by the proven whole Arrow equalities. -/
private def originalDiagramArrowIso :
    Arrow.mk (T := TotalCategory (polynomialTotalSemantics ℤ))
      (diagramTotalChange (diagram false) edge) ≅
    Arrow.mk (T := TotalCategory (polynomialTotalSemantics ℤ))
      (diagramTotalChange (diagram true) edge) :=
  eqToIso (diagramEdge_readout false) ≪≫ originalMixedComparison.toArrowIso ≪≫
    (eqToIso (diagramEdge_readout true)).symm

/-- The source projection of the same whole Arrow Iso retains the original swap with scalar -1. -/
def sourceVertexIso : diagramTotalModel (diagram false) false ≅ diagramTotalModel (diagram true) false :=
  Comma.leftIso originalDiagramArrowIso

/-- Its target projection retains the same original identity with scalar +1. -/
def targetVertexIso : diagramTotalModel (diagram false) true ≅ diagramTotalModel (diagram true) true :=
  Comma.rightIso originalDiagramArrowIso

/-- The source-vertex input recovers the complete existing source endpoint isomorphism. -/
theorem sourceVertexIso_readout :
    (eqToIso (diagramVertex_readout false false)).symm ≪≫ sourceVertexIso ≪≫
        eqToIso (diagramVertex_readout true false) = comparisons.source.toIso := by
  calc
    _ = Comma.leftIso originalMixedComparison.toArrowIso :=
      arrowIso_source_recovery (diagramEdge_readout false) (diagramEdge_readout true)
        originalMixedComparison.toArrowIso
    _ = comparisons.source.toIso := TotalComparison.toArrowIso_sourceIso originalMixedComparison

/-- The target-vertex input recovers the complete existing target endpoint isomorphism. -/
theorem targetVertexIso_readout :
    (eqToIso (diagramVertex_readout false true)).symm ≪≫ targetVertexIso ≪≫
        eqToIso (diagramVertex_readout true true) = comparisons.target.toIso := by
  calc
    _ = Comma.rightIso originalMixedComparison.toArrowIso :=
      arrowIso_target_recovery (diagramEdge_readout false) (diagramEdge_readout true)
        originalMixedComparison.toArrowIso
    _ = comparisons.target.toIso := TotalComparison.toArrowIso_targetIso originalMixedComparison

/-- The same public theory/state equations provide the native square required by the one cross-index Hom. -/
theorem original_mixed_edge_square :
    sourceVertexIso.hom ≫ diagramTotalChange (diagram true) edge =
      diagramTotalChange (diagram false) edge ≫ targetVertexIso.hom := by
  exact Arrow.w originalDiagramArrowIso.hom

end SHIGURE.ConstrainedChanges.PolynomialIndexedMixedFixture


namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedIndex

open CategoryTheory

/-- The two original translation indices with their specified walking Iso.
The instance is kept explicit and uses the existing induced groupoid. -/
def twoIndexGroupoid : Groupoid.{0} Bool :=
  InducedCategory.groupoid (Discrete PUnit) (fun _ : Bool => Discrete.mk PUnit.unit)

section

/-- Use the original two-index comparison arrows when constructing the endpoint gauge functors. -/
local instance : Groupoid.{0} Bool := twoIndexGroupoid

universe g h
variable {C : Type g} [Category.{h} C]

/-- Original endpoint theory gauges define every walking-index map. -/
def gaugeFunctor (A : C) (gauge : Bool → (A ≅ A)) : Bool ⥤ C where
  obj _ := A
  map {i j} _ := (gauge i).hom ≫ (gauge j).inv
  map_id i := Iso.hom_inv_id (gauge i)
  map_comp _ _ := by simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The original nonidentity theory Iso is the false-to-true index map. -/
def walkingFunctor {A : C} (α : A ≅ A) : Bool ⥤ C :=
  gaugeFunctor A (fun i => if i then Iso.refl A else α)

/-- The first cross-index map is the original whole theory hom. -/
theorem walkingFunctor_forward {A : C} (α : A ≅ A) (φ : false ⟶ true) :
    (walkingFunctor α).map φ = α.hom := Category.comp_id _

/-- The reverse cross-index map is the original whole inverse hom. -/
theorem walkingFunctor_reverse {A : C} (α : A ≅ A) (φ : true ⟶ false) :
    (walkingFunctor α).map φ = α.inv := Category.id_comp _

/-- Reverse the same original theory square using its two given endpoint Isos. -/
private theorem reverse_square {A B : C} (α : A ≅ A) (β : B ≅ B) (u v : A ⟶ B)
    (square : α.hom ≫ v = u ≫ β.hom) : α.inv ≫ u = v ≫ β.inv := by
  apply β.eq_comp_inv.2
  rw [Category.assoc, ← square, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The same original theory square supplies naturality for every arrow
between the two original translation indices, including their inverses. -/
def walkingTransformation {A B : C} (α : A ≅ A) (β : B ≅ B) (u v : A ⟶ B)
    (square : α.hom ≫ v = u ≫ β.hom) : walkingFunctor α ⟶ walkingFunctor β where
  app i := if i then v else u
  naturality {i j} _ := by
    cases i <;> cases j
    · change (α.hom ≫ α.inv) ≫ u = u ≫ (β.hom ≫ β.inv)
      rw [Iso.hom_inv_id, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
    · change (α.hom ≫ 𝟙 _) ≫ v = u ≫ (β.hom ≫ 𝟙 _)
      simpa only [Category.comp_id] using square
    · change (𝟙 _ ≫ α.inv) ≫ u = v ≫ (𝟙 _ ≫ β.inv)
      simpa only [Category.id_comp] using reverse_square α β u v square
    · change (𝟙 _ ≫ 𝟙 _) ≫ v = v ≫ (𝟙 _ ≫ 𝟙 _)
      simp only [Category.id_comp, Category.comp_id]

end

end SHIGURE.ConstrainedChanges.PolynomialIndexedMixedIndex


noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedNativeExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialTotalTerminals PolynomialMixedTerminalExamples
  PolynomialIndexedMixedFixture PolynomialIndexedMixedIndex
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

/-- Supply the original index inverses used by the simultaneous endpoint and edge comparison. -/
local instance : Groupoid.{0} Bool := twoIndexGroupoid
/-- Resolve the endpoint theory functors in the category underlying the original index comparisons. -/
local instance : Category.{0} Bool := twoIndexGroupoid.toCategory

/-- The one actual empty-Law polynomial theory already present at every original vertex. -/
private abbrev originalTheory : PolynomialTheory := theoryAtShape (spec false) shape rfl false

/-- The original whole source and target theory Isos, read from the accepted full native endpoints. -/
private def originalTheoryIso : Bool → (originalTheory ≅ originalTheory)
  | false => (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics ℤ)).mapIso sourceVertexIso
  | true => (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics ℤ)).mapIso targetVertexIso

/-- The original swap/identity edge translation remains the actual quotient theory map. -/
private def originalTheoryEdge (index : Bool) : originalTheory ⟶ originalTheory :=
  theoryEdgeAtShape (spec index) shape rfl edge

/-- The same original native square retains its original theory square under the owning forgetful functor. -/
private theorem originalTheorySquare :
    (originalTheoryIso false).hom ≫ originalTheoryEdge true =
      originalTheoryEdge false ≫ (originalTheoryIso true).hom := by
  have square := congrArg
    (fun H : diagramTotalModel (diagram false) false ⟶ diagramTotalModel (diagram true) true =>
      (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics ℤ)).map H)
    original_mixed_edge_square
  simpa only [CategoryTheory.Functor.map_comp] using square

/-- Every specified index arrow uses the original endpoint theory gauges, with the same original edge square. -/
private def originalTheoryIndex : OriginalTheoryIndex spec shape (fun _ => rfl) where
  map φ v := (walkingFunctor (originalTheoryIso v)).map φ
  map_id i v := (walkingFunctor (originalTheoryIso v)).map_id i
  map_comp φ ψ v := (walkingFunctor (originalTheoryIso v)).map_comp φ ψ
  square {i j} φ e := by
    rcases e with ⟨a, b, ⟨_, ha, hb⟩⟩
    subst a
    subst b
    cases i <;> cases j <;>
      exact (walkingTransformation (originalTheoryIso false) (originalTheoryIso true)
        (originalTheoryEdge false) (originalTheoryEdge true) originalTheorySquare).naturality φ

/-- The original shared-source labels are empty because the actual shared-sort sets are empty. -/
private instance sharedSourceNameEmpty (i v : Bool) : IsEmpty (SharedSourceNames (spec i) shape rfl v) := by
  change IsEmpty (Σ e : {e : shape.Edge // e.1 = v}, {s : Bool // s ∈ (∅ : Set Bool)})
  exact ⟨fun p => p.2.property⟩

/-- The original shared-target occurrence labels use those same empty shared-sort sets. -/
private instance sharedTargetNameEmpty (i v : Bool) : IsEmpty (SharedTargetNames (spec i) shape rfl v) := by
  change IsEmpty (Σ e : {e : shape.Edge // e.2.1 = v}, {s : Bool // s ∈ (∅ : Set Bool)})
  exact ⟨fun p => p.2.property⟩

/-- There is no fixed block in this same existing mixed fixture. -/
private instance fixedNameEmpty (i v : Bool) : IsEmpty (FixedNames (spec i) shape rfl v) := by
  change IsEmpty (Σ f : {f : Empty // (spec i).fixedVertex f = v},
    ((spec i).fixedSignature f.val).SortType)
  exact ⟨fun p => isEmptyElim p.1.val⟩

/-- There is no retained parameter in this same existing mixed fixture. -/
private instance parameterNameEmpty (i v : Bool) : IsEmpty (ParameterNames (spec i) shape rfl v) := by
  change IsEmpty {p : Empty // (spec i).parameterVertex p = v}
  exact ⟨fun p => isEmptyElim p.val⟩

/-- Empty original declaration names have their unique specified name correspondence. -/
private def emptyNameIndex (Names : Bool → Bool → Type)
    (position : (i v : Bool) → Names i v →
      (theoryAtShape (spec i) shape rfl v).obj.signature.SortType)
    [∀ i v, IsEmpty (Names i v)] :
    OriginalNameIndex spec shape (fun _ => rfl) originalTheoryIndex Names position where
  map _ _ p := isEmptyElim p
  map_id _ _ := by funext p; exact isEmptyElim p
  map_comp _ _ _ := by funext p; exact isEmptyElim p
  sort_map _ _ p := isEmptyElim p

/-- Original Pi theories, rank-one carriers and four declaration-name families define the actual index input. -/
def originalIndex : OriginalDiagramIndex spec shape (fun _ => rfl) where
  theory := originalTheoryIndex
  rank_map _ _ _ := rfl
  sharedSource := emptyNameIndex
    (fun i v => SharedSourceNames (spec i) shape rfl v)
    (fun i v => sharedSourceSort (spec i) shape rfl v)
  sharedTarget := emptyNameIndex
    (fun i v => SharedTargetNames (spec i) shape rfl v)
    (fun i v => sharedTargetSort (spec i) shape rfl v)
  fixed := emptyNameIndex
    (fun i v => FixedNames (spec i) shape rfl v)
    (fun i v => fixedSort (spec i) shape rfl v)
  parameter := emptyNameIndex
    (fun i v => ParameterNames (spec i) shape rfl v)
    (fun i v => parameterSort (spec i) shape rfl v)

/-- The specified false-to-true index arrow belongs to the existing induced groupoid. -/
def originalIndexArrow : (false : Bool) ⟶ true :=
  InducedCategory.homMk (F := fun _ : Bool => Discrete.mk PUnit.unit)
    (𝟙 (Discrete.mk PUnit.unit))

/-- The same positive/negative diagrams have their original full native comparison at the specified index arrow. -/
def mixedNativeComparison :
    Comparison originalIndex.theory.toTheoryIndex (originalIndex.nativeData (R := ℤ))
      ⟨false, diagram false⟩ ⟨true, diagram true⟩ where
  index := originalIndexArrow
  vertexIso v := by
    cases v
    · exact sourceVertexIso
    · exact targetVertexIso
  vertex_base v := by
    cases v
    · exact (walkingFunctor_forward (originalTheoryIso false) originalIndexArrow).symm
    · exact (walkingFunctor_forward (originalTheoryIso true) originalIndexArrow).symm
  square e := by
    rcases e with ⟨a, b, ⟨_, ha, hb⟩⟩
    subst a
    subst b
    exact original_mixed_edge_square
  shared_source K _ _ v p := by
    have originalName : SharedSourceNames (spec false) shape rfl v := p.1
    exact isEmptyElim originalName
  shared_target K _ _ v p := by
    have originalName : SharedTargetNames (spec false) shape rfl v := p.1
    exact isEmptyElim originalName
  fixed K _ _ v p := by
    have originalName : FixedNames (spec false) shape rfl v := p.1
    exact isEmptyElim originalName
  parameter K _ _ v p := by
    have originalName : ParameterNames (spec false) shape rfl v := p
    exact isEmptyElim originalName

/-- The actual native comparison retains the specified original translation-index arrow. -/
theorem mixedNativeComparison_index : mixedNativeComparison.index = originalIndexArrow := rfl

/-- Its full source endpoint is the same original swap with scalar minus one. -/
theorem mixedNativeComparison_source : mixedNativeComparison.vertexIso false = sourceVertexIso := rfl

/-- Its full target endpoint is the same original identity with scalar plus one. -/
theorem mixedNativeComparison_target : mixedNativeComparison.vertexIso true = targetVertexIso := rfl

/-- Its source edge remains the full existing positiveChange Hom, before any matrix or candidate conversion. -/
theorem mixedNativeComparison_positive_edge :
    HEq ((originalIndex.nativeData (R := ℤ)).edge false (diagram false) edge) positiveChange :=
  positive_edge_readout

/-- Its target edge remains the full existing negativeChange Hom, with the original sign. -/
theorem mixedNativeComparison_negative_edge :
    HEq ((originalIndex.nativeData (R := ℤ)).edge true (diagram true) edge) negativeChange :=
  negative_edge_readout

end SHIGURE.ConstrainedChanges.PolynomialIndexedMixedNativeExample

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedWordExample

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals PolynomialMixedTerminalExamples PolynomialIndexedMixedFixture
  PolynomialIndexedMixedIndex PolynomialIndexedMixedNativeExample

/-- Evaluate the mixed comparison and its inverse on the same original index arrows. -/
local instance : Groupoid.{0} Bool := twoIndexGroupoid
/-- Resolve the theory-index maps in the arithmetic quotes through that original index category. -/
local instance : Category.{0} Bool := twoIndexGroupoid.toCategory

/-- The two original independently supplied diagrams, at their original indices. -/
abbrev sourceDiagram : IndexedSemanticDiagram spec (R := ℤ) := ⟨false, diagram false⟩

/-- The target retains the original identity translation and scalar minus one. -/
abbrev targetDiagram : IndexedSemanticDiagram spec (R := ℤ) := ⟨true, diagram true⟩

/-- Use the original cross-index native Hom composition when evaluating the quoted mixed word. -/
local instance : Groupoid (IndexedSemanticDiagram spec (R := ℤ)) :=
  indexedSemanticGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex
/-- Use the full vertex-GL Hom labels to quote the same original mixed comparison. -/
local instance : Groupoid (IndexedDiagramCandidate spec ℤ) :=
  indexedCandidateGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex

/-- The same original mixed comparison is a comparison word between the
literal original arithmetic quotes in the same indexed Hpoly presentation. -/
def mixedComparisonWord :
    indexedDiagramSyntaxObject spec ℤ (indexedSemanticCandidate (R := ℤ) spec sourceDiagram) ⟶
      indexedDiagramSyntaxObject spec ℤ (indexedSemanticCandidate (R := ℤ) spec targetDiagram) :=
  (indexedDiagramQuotedHomEquiv (R := ℤ) spec shape (fun _ => rfl) originalIndex
    sourceDiagram targetDiagram).symm mixedNativeComparison

/-- Evaluation of that same word recovers the whole original mixed Hom,
including its specified index and both original endpoint inverse families. -/
theorem mixedComparisonWord_evaluation :
    indexedDiagramQuotedHomEquiv (R := ℤ) spec shape (fun _ => rfl) originalIndex
      sourceDiagram targetDiagram mixedComparisonWord = mixedNativeComparison :=
  indexedDiagramQuotedHomEquiv_apply_symm (R := ℤ) spec shape (fun _ => rfl) originalIndex
    sourceDiagram targetDiagram mixedNativeComparison

/-- The reverse comparison is the inverse of the very same syntax word. -/
def mixedInverseComparisonWord := Groupoid.inv mixedComparisonWord

/-- The inverse word returns the inverse original index and every original
inverse state map, rather than a separately chosen native comparison. -/
theorem mixedInverseComparisonWord_evaluation :
    indexedDiagramQuotedHomEquiv (R := ℤ) spec shape (fun _ => rfl) originalIndex
      targetDiagram sourceDiagram mixedInverseComparisonWord = mixedNativeComparison.symm := by
  calc
    _ = Groupoid.inv (indexedDiagramQuotedHomEquiv (R := ℤ) spec shape (fun _ => rfl)
        originalIndex sourceDiagram targetDiagram mixedComparisonWord) :=
      indexedDiagramQuotedHomEquiv_inv (R := ℤ) spec shape (fun _ => rfl) originalIndex
        sourceDiagram targetDiagram mixedComparisonWord
    _ = Groupoid.inv mixedNativeComparison := congrArg Groupoid.inv mixedComparisonWord_evaluation
    _ = mixedNativeComparison.symm := rfl

/-- Returning the evaluated original Hom recovers that same syntax-groupoid
word, as required by the other direction of the same all-Hom equivalence. -/
theorem mixedComparisonWord_return :
    (indexedDiagramQuotedHomEquiv (R := ℤ) spec shape (fun _ => rfl) originalIndex
      sourceDiagram targetDiagram).symm
      (indexedDiagramQuotedHomEquiv (R := ℤ) spec shape (fun _ => rfl) originalIndex
        sourceDiagram targetDiagram mixedComparisonWord) = mixedComparisonWord :=
  indexedDiagramQuotedHomEquiv_symm_apply (R := ℤ) spec shape (fun _ => rfl) originalIndex
    sourceDiagram targetDiagram mixedComparisonWord

/-- Read both full original endpoints from the same evaluated Hpoly word.
Only the accepted empty-Law presentation equalities are transported away. -/
def mixedWordReadback : TotalComparisonData (polynomialTotalSemantics ℤ)
    (booleanNaturalTotal ℤ) (booleanNaturalTotal ℤ)
    (booleanNaturalTotal ℤ) (booleanNaturalTotal ℤ) where
  source := TotalEndpointIso.ofIso
    ((eqToIso (diagramVertex_readout false false)).symm ≪≫
      (indexedDiagramQuotedHomEquiv (R := ℤ) spec shape (fun _ => rfl) originalIndex
        sourceDiagram targetDiagram mixedComparisonWord).vertexIso false ≪≫
      eqToIso (diagramVertex_readout true false))
  target := TotalEndpointIso.ofIso
    ((eqToIso (diagramVertex_readout false true)).symm ≪≫
      (indexedDiagramQuotedHomEquiv (R := ℤ) spec shape (fun _ => rfl) originalIndex
        sourceDiagram targetDiagram mixedComparisonWord).vertexIso true ≪≫
      eqToIso (diagramVertex_readout true true))

/-- Full source and target endpoint recovery identifies the same original
E22 data; the comparison's sort maps and original inverse states remain. -/
theorem mixedWordReadback_eq : mixedWordReadback = comparisons := by
  have source := congrArg
    (fun a : sourceDiagram ⟶ targetDiagram =>
      (eqToIso (diagramVertex_readout false false)).symm ≪≫ a.vertexIso false ≪≫
        eqToIso (diagramVertex_readout true false)) mixedComparisonWord_evaluation
  have target := congrArg
    (fun a : sourceDiagram ⟶ targetDiagram =>
      (eqToIso (diagramVertex_readout false true)).symm ≪≫ a.vertexIso true ≪≫
        eqToIso (diagramVertex_readout true true)) mixedComparisonWord_evaluation
  have sourceEndpoint : mixedWordReadback.source = comparisons.source :=
    (congrArg TotalEndpointIso.ofIso (source.trans sourceVertexIso_readout)).trans
      (TotalEndpointIso.ofIso_toIso comparisons.source)
  have targetEndpoint : mixedWordReadback.target = comparisons.target :=
    (congrArg TotalEndpointIso.ofIso (target.trans targetVertexIso_readout)).trans
      (TotalEndpointIso.ofIso_toIso comparisons.target)
  exact TotalComparisonData.ext sourceEndpoint targetEndpoint

/-- The same word readback satisfies the original mixed square on the same
positive swap with scalar one and negative identity with scalar minus one arrows. -/
theorem mixedWordReadback_square : mixedWordReadback.Square positiveChange negativeChange := by
  rw [mixedWordReadback_eq]
  exact ⟨theory_square, state_square⟩

/-- The same readback rejects the original wrong identity/+1 state, even
though its original theory square is unchanged. -/
theorem mixedWordReadback_no_wrong_square :
    ¬ mixedWordReadback.Square positiveChange wrongNegativeChange := by
  rw [mixedWordReadback_eq]
  exact no_wrong_state_square

/-- The original nonidentity source theory comparison is recovered from the
same evaluated word, not only from a separate native example. -/
theorem mixedWordReadback_nonidentity :
    mixedWordReadback.source.theoryIso.hom ≠ 𝟙 polynomialBooleanTheory := by
  rw [mixedWordReadback_eq]
  exact theory_comparison_nonidentity

/-- Rank one is the original prescribed rank after any original sort map. -/
def mixedWordReadback_source_rank :
    (((polynomialTotalSemantics ℤ).map mixedWordReadback.source.theoryIso.hom.op.toLoc).toFunctor.obj
      (booleanNaturalTotal ℤ).fiber).1 = (booleanNaturalTotal ℤ).fiber.1 :=
  (PolynomialIndexedPoints.pullback_rank mixedWordReadback.source.theoryIso.hom
    (booleanNaturalTotal ℤ).fiber).trans (by funext s; rfl)

/-- Endpoint equality preserves all full GL entries at their original rank
normalizations, including rank zero and arbitrary coefficient rings. -/
private theorem endpointMatrices_congr {R : Type u} [CommRing R]
    {X Y : TotalCategory (polynomialTotalSemantics R)}
    (d e : TotalEndpointIso (polynomialTotalSemantics R) X Y)
    (sameD : (((polynomialTotalSemantics R).map d.theoryIso.hom.op.toLoc).toFunctor.obj Y.fiber).1 = X.fiber.1)
    (sameE : (((polynomialTotalSemantics R).map e.theoryIso.hom.op.toLoc).toFunctor.obj Y.fiber).1 = X.fiber.1)
    (same : d = e) : polynomialEndpointMatrices d sameD = polynomialEndpointMatrices e sameE := by
  cases same
  rfl

/-- The same candidate word recovers the original full source GL family,
including the swap with scalar minus one and its independent inverse family. -/
theorem mixedWordReadback_source_matrices :
    polynomialEndpointMatrices mixedWordReadback.source mixedWordReadback_source_rank =
      mixedSourceMatrices :=
  endpointMatrices_congr mixedWordReadback.source comparisons.source
    mixedWordReadback_source_rank rfl (congrArg TotalComparisonData.source mixedWordReadback_eq)

end SHIGURE.ConstrainedChanges.PolynomialIndexedMixedWordExample

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedContextInputExample

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialSupportedTerminals PolynomialIndexedOriginalDiagrams
  PolynomialIndexedNativeComparisons PolynomialIndexedMixedFixture
  PolynomialIndexedMixedIndex PolynomialIndexedMixedNativeExample

/-- Compose and invert the original translation-index arrows in the raw representative producer. -/
local instance : Groupoid.{0} Bool := twoIndexGroupoid
/-- Use those index morphisms in the product theory functor, with the shape path category fixed separately. -/
local instance : Category.{0} Bool := twoIndexGroupoid.toCategory

/-- Fix the path category at the original shape quiver, so the independent
Bool index category cannot supply the quiver of a shape vertex. The product
then uses the same ordinary product dictionary as the original generic API. -/
local instance pathCategory : Category.{0} (Paths shape.Vertex) :=
  @Paths.categoryPaths shape.Vertex shape.quiver

local notation "pairSpecs" => indexedPathSpecs spec shape
local notation "pairVertices" => indexedPathVertex spec shape (fun _ => rfl)
local notation "originalF" => originalProductTheoryFunctor originalIndex.theory.toTheoryIndex

/-- All original contexts are the full declarations of their original
vertex presentations; neither models nor a target context action are input. -/
def fullU (i : Bool) (v : (spec i).shape.Vertex) :
    DeclarationContext (diagramPresentation (spec i) v) :=
  DeclarationContext.full (diagramPresentation (spec i) v)

/-- Read the original generated theory edge before extending it to paths.
The TheoryIndex constructor stores exactly theoryEdgeAtShape of the same
original specification and its same shape equality. -/
private theorem originalEdgeClass (index : Bool) (e : shape.Edge) :
    (originalIndex.theory.toTheoryIndex.edgeTheory e).app index =
      (ObjectProperty.homMk (Theory.ofInterpretation ((spec index).interpretation e)) :
        theoryAtShape (spec index) shape rfl e.1 ⟶
          theoryAtShape (spec index) shape rfl e.2.1) := by
  change theoryEdgeAtShape (spec index) shape rfl e = _
  rfl

/-- The original lifted path action represents exactly the stored original
path interpretation, including the literal original generator at length one. -/
private theorem pathClass (index : Bool) {a b : shape.Vertex}
    (p : @Quiver.Path shape.Vertex shape.quiver a b) :
    ObjectProperty.homMk (Theory.ofInterpretation (storedPathInterpretation (spec index) p)) =
      ((originalTheoryPathFunctor originalIndex.theory.toTheoryIndex).map p).app index := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    cases p with
    | nil =>
      change ObjectProperty.homMk (Theory.ofInterpretation ((spec index).interpretation ⟨_,_,e⟩)) =
        ((originalTheoryPathFunctor originalIndex.theory.toTheoryIndex).map
          (@Quiver.Hom.toPath shape.Vertex shape.quiver _ _ e)).app index
      dsimp only [originalTheoryPathFunctor]
      simpa only [Paths.lift_toPath] using (originalEdgeClass index ⟨a,c,e⟩).symm
    | cons r e₀ =>
      let prior : (show Paths shape.Vertex from a) ⟶ (show Paths shape.Vertex from b) :=
        @Quiver.Path.cons shape.Vertex shape.quiver _ _ _ r e₀
      let last : (show Paths shape.Vertex from b) ⟶ (show Paths shape.Vertex from c) :=
        @Quiver.Hom.toPath shape.Vertex shape.quiver _ _ e
      have lastClass :
          ((originalTheoryPathFunctor originalIndex.theory.toTheoryIndex).map last).app index =
            (ObjectProperty.homMk (Theory.ofInterpretation ((spec index).interpretation ⟨b,c,e⟩)) :
              theoryAtShape (spec index) shape rfl b ⟶ theoryAtShape (spec index) shape rfl c) := by
        dsimp only [last, originalTheoryPathFunctor]
        simpa only [Paths.lift_toPath] using originalEdgeClass index ⟨b,c,e⟩
      have classCompose :
          (ObjectProperty.homMk (Theory.ofInterpretation
            (((spec index).interpretation ⟨b,c,e⟩).comp
              (storedPathInterpretation (spec index) prior))) :
                theoryAtShape (spec index) shape rfl a ⟶ theoryAtShape (spec index) shape rfl c) =
            (ObjectProperty.homMk (Theory.ofInterpretation (storedPathInterpretation (spec index) prior)) :
              theoryAtShape (spec index) shape rfl a ⟶ theoryAtShape (spec index) shape rfl b) ≫
            (ObjectProperty.homMk (Theory.ofInterpretation ((spec index).interpretation ⟨b,c,e⟩)) :
              theoryAtShape (spec index) shape rfl b ⟶ theoryAtShape (spec index) shape rfl c) := by
        apply ObjectProperty.hom_ext
        exact (Theory.ofInterpretation_comp _ _).symm
      have mapped := congrArg
        (fun η : originalIndex.theory.toTheoryIndex.theory a ⟶
          originalIndex.theory.toTheoryIndex.theory c => η.app index)
        ((originalTheoryPathFunctor originalIndex.theory.toTheoryIndex).map_comp prior last)
      simp only [NatTrans.comp_app] at mapped
      change _ = ((originalTheoryPathFunctor originalIndex.theory.toTheoryIndex).map
        (prior ≫ last)).app index
      exact classCompose.trans
        ((congrArg₂ (fun f g => f ≫ g) ih lastClass.symm).trans mapped.symm)

/-- Keep each original within-index stored path representative. Across
indices choose once from the original product theory arrow, before any context. -/
def representative {x y : Bool × Paths shape.Vertex} (h : x ⟶ y) :
    Interpretation ((pairSpecs x).theory (pairVertices x))
      ((pairSpecs y).theory (pairVertices y)) :=
  if x.1 = y.1 then storedPathInterpretation (spec x.1) h.2
  else Quotient.out ((originalF).map h).hom

/-- The chosen original representatives all represent the same original
index/path action constructed from originalIndex, rather than an added action. -/
theorem representative_class {x y : Bool × Paths shape.Vertex} (h : x ⟶ y) :
    ObjectProperty.homMk (Theory.ofInterpretation (representative h)) = (originalF).map h := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  rcases h with ⟨φ,p⟩
  by_cases same : i = j
  · subst j
    have identity : φ = 𝟙 i := InducedCategory.hom_ext (Subsingleton.elim _ _)
    subst φ
    simp only [representative]
    change ObjectProperty.homMk (Theory.ofInterpretation (storedPathInterpretation (spec i) p)) =
      (originalIndex.theory.toTheoryIndex.theory a).map (𝟙 i) ≫
        ((originalTheoryPathFunctor originalIndex.theory.toTheoryIndex).map p).app i
    rw [(originalIndex.theory.toTheoryIndex.theory a).map_id, Category.id_comp]
    exact pathClass i p
  · simp only [representative, if_neg same]
    apply ObjectProperty.hom_ext
    exact Quotient.out_eq ((originalF).map (⟨φ,p⟩ : (⟨i,a⟩ : Bool × Paths shape.Vertex) ⟶ ⟨j,b⟩)).hom

/-- Unit sort equality is the sort-map image of the original functor unit. -/
private theorem unitSorts (x : Bool × Paths shape.Vertex) :
    (representative (𝟙 x)).onSort = id := by
  have same := congrArg (fun k : (originalF).obj x ⟶ (originalF).obj x => Theory.sortMap k.hom)
    ((representative_class (𝟙 x)).trans ((originalF).map_id x))
  simpa only [Theory.sortMap_ofInterpretation, ObjectProperty.FullSubcategory.id_hom,
    Theory.sortMap_id] using same

/-- Composition sort equality is the sort-map image of original functor
composition. No completed native comparison is supplied to this proof. -/
private theorem compositionSorts {x y z : Bool × Paths shape.Vertex} (f : x ⟶ y) (g : y ⟶ z) :
    (representative (f ≫ g)).onSort = (representative g).onSort ∘ (representative f).onSort := by
  have represented := (representative_class (f ≫ g)).trans
    (((originalF).map_comp f g).trans
      (congrArg₂ (fun a b => a ≫ b) (representative_class f).symm (representative_class g).symm))
  have same := congrArg (fun k : (originalF).obj x ⟶ (originalF).obj z => Theory.sortMap k.hom) represented
  simpa only [ObjectProperty.FullSubcategory.comp_hom, Theory.sortMap_comp,
    Theory.sortMap_ofInterpretation] using same

/-- Original representatives and original unit/composition comparison data
for the actual product index. All primitive witness slots are the original
empty primitive families, so no new proof-tree certificate is accepted. -/
def representatives : IndexedVertexRepresentatives pairSpecs pairVertices where
  representative := representative
  unit x := {
    sorts := unitSorts x
    operation op := by
      cases op with
      | total t => change Empty at t; exact nomatch t
      | quantity q => change Empty at q; exact nomatch q
      | partialOp p => change Empty at p; exact nomatch p
    relation r := by change Empty at r; exact nomatch r
    partialDomain p := by change Empty at p; exact nomatch p }
  composition f g := {
    sorts := compositionSorts f g
    operation op := by
      cases op with
      | total t => change Empty at t; exact nomatch t
      | quantity q => change Empty at q; exact nomatch q
      | partialOp p => change Empty at p; exact nomatch p
    relation r := by change Empty at r; exact nomatch r
    partialDomain p := by change Empty at p; exact nomatch p }

/-- The full contexts retain every declaration in the same actual chosen
representatives and both trees of each chosen unit and composition. -/
def supported : representatives.chosen.Closed
    (indexedPathContexts spec shape (fun _ => rfl) fullU) where
  representative f := representativeSupported_full (representatives.chosen.rep f) _
  unit _ := {
    operation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
    relation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
    partialDomain _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩ }
  composition _ _ := {
    operation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
    relation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
    partialDomain _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩ }
  identificationLeft a := nomatch a
  identificationRight a := nomatch a
  identification a := nomatch a

/-- At the original index arrows these representatives give exactly the
original raw quotient theory maps, before any selected context model exists. -/
theorem index_base {i j : Bool} (φ : i ⟶ j) (v : shape.Vertex) :
    ObjectProperty.homMk (Theory.ofInterpretation
      (interpretationAtShape (spec i) (spec j) shape rfl rfl v v
        (representatives.representative
          (⟨φ, (@Quiver.Path.nil shape.Vertex shape.quiver v)⟩ : (⟨i,v⟩ : Bool × Paths shape.Vertex) ⟶ ⟨j,v⟩)))) =
      originalIndex.theory.map φ v := by
  change (ObjectProperty.homMk
    (@Theory.ofInterpretation
      ((pairSpecs (⟨i,v⟩ : Bool × Paths shape.Vertex)).theory
        (pairVertices (⟨i,v⟩ : Bool × Paths shape.Vertex)))
      ((pairSpecs (⟨j,v⟩ : Bool × Paths shape.Vertex)).theory
        (pairVertices (⟨j,v⟩ : Bool × Paths shape.Vertex)))
      (representative (⟨φ, (@Quiver.Path.nil shape.Vertex shape.quiver v)⟩ :
        (⟨i,v⟩ : Bool × Paths shape.Vertex) ⟶ ⟨j,v⟩))) :
      (originalF).obj (⟨i,v⟩ : Bool × Paths shape.Vertex) ⟶
        (originalF).obj (⟨j,v⟩ : Bool × Paths shape.Vertex)) = originalIndex.theory.map φ v
  exact (representative_class _).trans
    (originalProductTheoryFunctor_index originalIndex.theory.toTheoryIndex φ v)

/-- The original generator and every original inference node are kept
literally; storedPathInterpretation does not insert an initial identity tree. -/
theorem edge_tree (i : Bool) (e : shape.Edge) :
    HEq (representatives.representative
      (⟨𝟙 i, (@Quiver.Hom.toPath shape.Vertex shape.quiver e.1 e.2.1 e.2.2)⟩ : (⟨i,e.1⟩ : Bool × Paths shape.Vertex) ⟶ ⟨i,e.2.1⟩))
      ((spec i).interpretation (originalEdgeFromShape (spec i) shape rfl e)) := by
  change HEq (if i = i then storedPathInterpretation (spec i) (@Quiver.Hom.toPath shape.Vertex shape.quiver e.1 e.2.1 e.2.2) else _) _
  rw [if_pos rfl]
  exact HEq.rfl

/-- The whole raw full-context input is generated from the original mixed
index and original finite specifications; no native action or comparison is input. -/
def contextInput : IndexedContextInput spec shape (fun _ => rfl) originalIndex fullU where
  representatives := representatives
  supported := supported
  index_base := index_base
  edge_tree := edge_tree
  sharedSource_names _ _ _ _ := Set.mem_univ _
  sharedTarget_names _ _ _ _ := Set.mem_univ _
  parameter_names _ _ _ _ := Set.mem_univ _

end SHIGURE.ConstrainedChanges.PolynomialIndexedMixedContextInputExample

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedContextInputExample

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialSupportedTerminals PolynomialIndexedMixedFixture

noncomputable section

/-- The original shape path category is fixed directly, independently of
any Bool translation-index category used by another consumer. -/
local instance fiberPathCategory : Category.{0} (Paths shape.Vertex) :=
  @Paths.categoryPaths shape.Vertex shape.quiver

/-- Use the original stored path representatives. Unit and composition sort
equalities are the original ones, and every primitive witness slot is an
original empty family; no default representative or native action is chosen. -/
def fiberPathTrees (i : Bool) : DiagramPathTrees (spec i) where
  unit _ := {
    sorts := rfl
    operation op := by
      cases op with
      | total t => change Empty at t; exact nomatch t
      | quantity q => change Empty at q; exact nomatch q
      | partialOp p => change Empty at p; exact nomatch p
    relation r := by change Empty at r; exact nomatch r
    partialDomain p := by change Empty at p; exact nomatch p }
  composition p q := {
    sorts := (storedPathInterpretation_comp (spec i) p q).onSort_eq
    operation op := by
      cases op with
      | total t => change Empty at t; exact nomatch t
      | quantity q => change Empty at q; exact nomatch q
      | partialOp a => change Empty at a; exact nomatch a
    relation r := by change Empty at r; exact nomatch r
    partialDomain a := by change Empty at a; exact nomatch a }
  identification r := by change Empty at r; exact nomatch r

/-- The same full vertex contexts retain the actual original path
representatives and both chosen trees of each unit and composition. -/
theorem fiberPathClosed (i : Bool) :
    (diagramPathChoices (spec i) (fiberPathTrees i)).Closed
      (fun v => fullU i (show (spec i).shape.Vertex from v)) := {
  representative p := representativeSupported_full
    ((diagramPathChoices (spec i) (fiberPathTrees i)).rep p) _
  unit _ := {
    operation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
    relation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
    partialDomain _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩ }
  composition _ _ := {
    operation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
    relation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
    partialDomain _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩ }
  identificationLeft r := by change Empty at r; exact nomatch r
  identificationRight r := by change Empty at r; exact nomatch r
  identification r := by change Empty at r; exact nomatch r }

/-- Every fixed-sort retention input is discharged from the same original
empty fixed-block names, without introducing any model or fixed comparison. -/
theorem fiberFixedSorts (i : Bool) :
    ∀ f s, Declaration.sort (((spec i).fixedNames f).val.onSort s) ∈
      (fullU i ((spec i).fixedVertex f)).declarations := by
  intro f
  change Empty at f
  exact nomatch f

/-- The original empty fixed-block names also discharge total-operation retention. -/
theorem fiberFixedTotals (i : Bool) :
    ∀ f t, Declaration.total (((spec i).fixedNames f).val.onTotal t) ∈
      (fullU i ((spec i).fixedVertex f)).declarations := by
  intro f
  change Empty at f
  exact nomatch f

/-- Quantity retention uses those same original fixed-block names. -/
theorem fiberFixedQuantities (i : Bool) :
    ∀ f q, Declaration.quantity (((spec i).fixedNames f).val.onQuantity q) ∈
      (fullU i ((spec i).fixedVertex f)).declarations := by
  intro f
  change Empty at f
  exact nomatch f

/-- The original extra-equation index is empty; its coordinate support
input therefore closes without an additional semantic or arithmetic equation. -/
theorem fiberExtraSupport (i : Bool) :
    ∀ e, (↑((spec i).extraEquation e).vars : Set (spec i).Coordinate) ⊆
      retainedDiagramCoordinates (spec i) (fullU i) := by
  intro e
  change Empty at e
  exact nomatch e

/-- The original unit-value index is empty, so its original support input
requires neither a chosen inverse nor a completed target unit equation. -/
theorem fiberUnitSupport (i : Bool) :
    ∀ e, (↑((spec i).unitValue e).vars : Set (spec i).Coordinate) ⊆
      retainedDiagramCoordinates (spec i) (fullU i) := by
  intro e
  change Empty at e
  exact nomatch e

end
end SHIGURE.ConstrainedChanges.PolynomialIndexedMixedContextInputExample


namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedNativeExample

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals PolynomialMixedTerminalExamples PolynomialIndexedMixedFixture
  PolynomialIndexedMixedIndex PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

/-- Retain the original comparison index under the integer-to-mod-two coefficient change. -/
local instance : Groupoid.{0} Bool := twoIndexGroupoid
/-- Resolve the reduced theory-index maps in the category of the original indices. -/
local instance : Category.{0} Bool := twoIndexGroupoid.toCategory

/-- The exact existing integer reduction used by the original mixed fixture. -/
def indexedMixedReduction : ℤ →ₐ[ℤ] ZMod 2 :=
  NaturalInterpretationDegreeExamples.reductionRingHom.toIntAlgHom

/-- This same coefficient arrow is nonflat by the existing explicit example. -/
theorem indexedMixedReduction_not_flat : ¬ Module.Flat ℤ (ZMod 2) :=
  NaturalInterpretationDegreeExamples.reductionRingHom_not_flat

/-- The same original indexed native comparison is sent through the actual
constructed coefficient functor, retaining its original two indices. -/
def indexedReducedMixedComparison :
    Comparison originalIndex.theory.toTheoryIndex (originalIndex.nativeData (R := ZMod 2))
      (PolynomialIndexedCoefficients.object spec indexedMixedReduction ⟨false, diagram false⟩)
      (PolynomialIndexedCoefficients.object spec indexedMixedReduction ⟨true, diagram true⟩) := by
  letI := indexedSemanticGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex
  letI := indexedSemanticGroupoid (R := ZMod 2) spec shape (fun _ => rfl) originalIndex
  exact (indexedSemanticCoefficientFunctor spec shape (fun _ => rfl) originalIndex
    indexedMixedReduction).map mixedNativeComparison

/-- Nonflat transport retains the exact original false-to-true index arrow. -/
theorem indexedReducedMixedComparison_index :
    indexedReducedMixedComparison.index = originalIndexArrow := by
  exact (PolynomialIndexedCoefficients.comparison_index spec shape (fun _ => rfl)
    originalIndex indexedMixedReduction mixedNativeComparison).trans mixedNativeComparison_index

/-- The full original mixed square is preserved on this actual coefficient
functor image, with its original nonidentity source theory comparison. -/
theorem indexedReducedMixedComparison_square :
    (indexedReducedMixedComparison.vertexIso false).hom ≫
        (originalIndex.nativeData (R := ZMod 2)).edge true
          (PolynomialIndexedCoefficients.object spec indexedMixedReduction ⟨true, diagram true⟩).2 edge =
      (originalIndex.nativeData (R := ZMod 2)).edge false
          (PolynomialIndexedCoefficients.object spec indexedMixedReduction ⟨false, diagram false⟩).2 edge ≫
        (indexedReducedMixedComparison.vertexIso true).hom :=
  indexedReducedMixedComparison.square edge

/-- The reduced source uses the exact original source Iso under the owning
strong coefficient action; no new endpoint or replacement quote is chosen. -/
theorem indexedReducedMixedComparison_source_hom :
    (indexedReducedMixedComparison.vertexIso false).hom =
      eqToHom (PolynomialIndexedCoefficients.vertexEquality spec shape (fun _ => rfl)
        indexedMixedReduction ⟨false, diagram false⟩ false) ≫
      (PolynomialIndexedCoefficients.totalFunctor indexedMixedReduction.toRingHom).map sourceVertexIso.hom ≫
      eqToHom (PolynomialIndexedCoefficients.vertexEquality spec shape (fun _ => rfl)
        indexedMixedReduction ⟨true, diagram true⟩ false).symm := by
  change (PolynomialIndexedCoefficients.vertexIso spec shape (fun _ => rfl) originalIndex
    indexedMixedReduction mixedNativeComparison false).hom = _
  rw [PolynomialIndexedCoefficients.vertexIso_hom, mixedNativeComparison_source]

/-- The reduced target likewise uses the exact original target Iso and the
same coefficient model equalities on the original indexed diagrams. -/
theorem indexedReducedMixedComparison_target_hom :
    (indexedReducedMixedComparison.vertexIso true).hom =
      eqToHom (PolynomialIndexedCoefficients.vertexEquality spec shape (fun _ => rfl)
        indexedMixedReduction ⟨false, diagram false⟩ true) ≫
      (PolynomialIndexedCoefficients.totalFunctor indexedMixedReduction.toRingHom).map targetVertexIso.hom ≫
      eqToHom (PolynomialIndexedCoefficients.vertexEquality spec shape (fun _ => rfl)
        indexedMixedReduction ⟨true, diagram true⟩ true).symm := by
  change (PolynomialIndexedCoefficients.vertexIso spec shape (fun _ => rfl) originalIndex
    indexedMixedReduction mixedNativeComparison true).hom = _
  rw [PolynomialIndexedCoefficients.vertexIso_hom, mixedNativeComparison_target]

end SHIGURE.ConstrainedChanges.PolynomialIndexedMixedNativeExample
