import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleCoefficientCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualModelComparisons

/-! # Coefficient restriction and the actual Part I word diagrams

Each test algebra for the new coefficient ring is used as the same test
algebra with restricted scalars. All comparisons are at the original
vertices and use the original pullback of the composite interpretation.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts.Interpreted

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R S T : Type u}
variable [CommRing k] [CommRing R] [CommRing S] [CommRing T]
variable {L : WithAuthoredCharts V k}
variable (I : L.Interpreted) (c : k →+* R) (f : R →+* S)

private abbrev restrictCoefficient (f : R →+* S) [Algebra S T] : Algebra R T :=
  ((algebraMap S T).comp f).toAlgebra

/-- Restriction to the same test ring commutes with realizing the genuine
vertex model, including values of the original operations and quantities. -/
theorem modelAt_coefficientChange [Algebra S T]
    (A : SemanticObject L.presentation c) (v : Fin V.vertexCount) :
    ModelAt (L := L) (f.comp c) ((semanticBaseChange f L.presentation c).obj A) v T =
      @ModelAt _ _ _ _ _ L c A v T _ (restrictCoefficient f) := by
  rfl

/-- The pullback comparison at the same test algebra along a genuine original
word of interpretations. Both objects satisfy the original source theory. -/
def wordPullbackCoefficientIso [Algebra S T]
    (A : SemanticObject L.presentation c) {a b : Fin V.vertexCount} (p : V.Word a b) :
    (I.wordInterpretation p).pullbackModel
      (ModelAt (L := L) (f.comp c) ((semanticBaseChange f L.presentation c).obj A) b T) ≅
    (I.wordInterpretation p).pullbackModel
      (@ModelAt _ _ _ _ _ L c A b T _ (restrictCoefficient f)) :=
  eqToIso (congrArg (I.wordInterpretation p).pullbackModel
    (modelAt_coefficientChange (T := T) c f A b))

private theorem state_coefficientChange [Algebra S T]
    (A : SemanticObject L.presentation c) (g : Fin V.generatorCount)
    (s : V.PartISort (V.source g)) (x : V.partICarrier (V.source g) T s) :
    partIState g ((semanticBaseChange f L.presentation c).obj A).val s x =
      (letI : Algebra R T := restrictCoefficient f
       partIState g A.val s x) := by
  cases s <;> rfl

/-- The actual state map has the same sort functions under restriction,
even when the intermediate vertex changes along a compound word. -/
theorem primitiveWordMap_coefficientChange [Algebra S T]
    (A : SemanticObject L.presentation c) {a b : Fin V.vertexCount} (p : V.Word a b) :
    (I.primitiveWordMap (f.comp c) ((semanticBaseChange f L.presentation c).obj A)
      (T := T) p).onSort =
    (letI : Algebra R T := restrictCoefficient f
     I.primitiveWordMap c A (T := T) p).onSort := by
  change (I.wordStateMap (f.comp c) ((semanticBaseChange f L.presentation c).obj A)
      (T := T) p).onSort =
    (letI : Algebra R T := restrictCoefficient f
     I.wordStateMap c A (T := T) p).onSort
  letI : Algebra R T := restrictCoefficient f
  rw [I.wordStateMap_onSort, I.wordStateMap_onSort]
  induction p with
  | nil => rfl
  | snoc g p ih =>
    funext s x
    simp only [wordCarrierMap]
    rw [congrFun (congrFun ih s) x]
    exact state_coefficientChange c f A g ((I.wordInterpretation p).onSort s)
      (I.wordCarrierMap c A p s x)

/-- Realizing the restricted semantic comparison matches the vertex
comparison of the original models, at every test algebra. -/
theorem vertexModelIso_coefficientChange [Algebra S T]
    {A B : SemanticObject L.presentation c} (m : SemanticComparison A.val B.val)
    (v : Fin V.vertexCount) :
    (vertexModelIso (L := L) (f.comp c)
      (A := (semanticBaseChange f L.presentation c).obj A)
      (B := (semanticBaseChange f L.presentation c).obj B) (m.map f) v T).hom.hom.onSort =
      (letI : Algebra R T := restrictCoefficient f
       (vertexModelIso (L := L) c (A := A) (B := B) m v T).hom.hom.onSort) := by
  funext s x
  cases s <;> rfl

/-- Restriction also commutes with the map between the actual word
pullbacks used by the square of a genuine model comparison. -/
theorem pulledVertexIso_coefficientChange [Algebra S T]
    {A B : SemanticObject L.presentation c} (m : SemanticComparison A.val B.val)
    {a b : Fin V.vertexCount} (p : V.Word a b) :
    ((I.wordInterpretation p).pullbackStructureMap
      (vertexModelIso (L := L) (f.comp c)
      (A := (semanticBaseChange f L.presentation c).obj A)
      (B := (semanticBaseChange f L.presentation c).obj B) (m.map f) b T).hom).onSort =
    (letI : Algebra R T := restrictCoefficient f
     ((I.wordInterpretation p).pullbackStructureMap
      (vertexModelIso (L := L) c (A := A) (B := B) m b T).hom).onSort) := by
  funext s x
  exact congrFun (congrFun (vertexModelIso_coefficientChange (T := T) c f m b)
    ((I.wordInterpretation p).onSort s)) x

/-- Evaluating the actual coefficient-changed rule gives the very same
vertex model as restricting the test-algebra scalars of the original rule. -/
theorem actualModelAt_coefficientChange [Algebra S T]
    (x : SyntaxGroupoid (PolynomialRules.presentation L.presentation c)) (v : Fin V.vertexCount) :
    ModelAt (L := L) (f.comp c)
      ((PolynomialRules.actualEvaluation L.presentation (f.comp c)).obj
        ((PolynomialRules.changeWords L.presentation c f).obj x)) v T =
    (letI : Algebra R T := restrictCoefficient f
     ModelAt (L := L) c ((PolynomialRules.actualEvaluation L.presentation c).obj x) v T) := by
  let F := fun A : SemanticObject L.presentation (f.comp c) => ModelAt (L := L) (f.comp c) A v T
  exact (congrArg F (PolynomialRules.changedEvaluation_eq L.presentation c f x)).trans
    (modelAt_coefficientChange (T := T) c f _ v)

/-- The comparison for the actual evaluated rule at the target of an
original word is carried through that word's genuine pullback functor. -/
def actualWordPullbackCoefficientIso [Algebra S T]
    (x : SyntaxGroupoid (PolynomialRules.presentation L.presentation c))
    {a b : Fin V.vertexCount} (p : V.Word a b) :
    (I.wordInterpretation p).pullbackModel
      (ModelAt (L := L) (f.comp c)
        ((PolynomialRules.actualEvaluation L.presentation (f.comp c)).obj
          ((PolynomialRules.changeWords L.presentation c f).obj x)) b T) ≅
    (I.wordInterpretation p).pullbackModel
      (letI : Algebra R T := restrictCoefficient f
       ModelAt (L := L) c ((PolynomialRules.actualEvaluation L.presentation c).obj x) b T) :=
  (I.wordInterpretation p).pullback.mapIso (eqToIso (actualModelAt_coefficientChange (T := T) c f x b))

/-- The state map of the actual changed rule has the original sort
functions at the restricted test algebra. -/
theorem actualWordStateMap_coefficientChange [Algebra S T]
    (x : SyntaxGroupoid (PolynomialRules.presentation L.presentation c))
    {a b : Fin V.vertexCount} (p : V.Word a b) :
    (I.actualWordStateMap (f.comp c) ((PolynomialRules.changeWords L.presentation c f).obj x)
      T p).onSort =
    (letI : Algebra R T := restrictCoefficient f
     (I.actualWordStateMap c x T p).onSort) := by
  change (I.primitiveWordMap (f.comp c)
      ((PolynomialRules.actualEvaluation L.presentation (f.comp c)).obj
        ((PolynomialRules.changeWords L.presentation c f).obj x)) (T := T) p).onSort =
    (letI : Algebra R T := restrictCoefficient f
     (I.primitiveWordMap c ((PolynomialRules.actualEvaluation L.presentation c).obj x)
       (T := T) p).onSort)
  let onSort : SemanticObject L.presentation (f.comp c) →
      (s : V.PartISort a) → V.partICarrier a T s →
        V.partICarrier b T ((I.wordInterpretation p).onSort s) :=
    fun A => (I.primitiveWordMap (f.comp c) A (T := T) p).onSort
  have same := congrArg onSort (PolynomialRules.changedEvaluation_eq L.presentation c f x)
  exact same.trans (I.primitiveWordMap_coefficientChange (T := T) c f
    ((PolynomialRules.actualEvaluation L.presentation c).obj x) p)

private theorem modelTransport_onSort {Q : Theory} {A B : SHIGURE.Model Q}
    (h : A = B) (s : Q.signature.SortType) :
    HEq ((eqToHom h : A ⟶ B).hom.onSort s) (id : A.obj.carrier s → A.obj.carrier s) := by
  cases h
  rfl

/-- The comparison for the genuine pullback intertwines the actual changed
state map with the original state map on the restricted test algebra. -/
theorem actualWordPullbackCoefficientIso_square [Algebra S T]
    (x : SyntaxGroupoid (PolynomialRules.presentation L.presentation c))
    {a b : Fin V.vertexCount} (p : V.Word a b) :
    let F := PolynomialRules.changeWords L.presentation c f
    let source := eqToIso (actualModelAt_coefficientChange (T := T) c f x a)
    (primitiveReductMap (I.actualWordPullbackCoefficientIso (T := T) c f x p).hom.hom).comp
        (I.actualWordStateMap (f.comp c) (F.obj x) T p) =
      (letI : Algebra R T := restrictCoefficient f
       I.actualWordStateMap c x T p).comp (primitiveReductMap source.hom.hom) := by
  apply StructureMap.ext
  intro s w
  have ha := modelTransport_onSort (actualModelAt_coefficientChange (T := T) c f x a) s
  have hb := modelTransport_onSort
    (congrArg (I.wordInterpretation p).pullbackModel
      (actualModelAt_coefficientChange (T := T) c f x b)) s
  have source := congrFun (eq_of_heq ha) w
  have target := eq_of_heq hb
  change ((I.wordInterpretation p).pullback.map
      (eqToHom (actualModelAt_coefficientChange (T := T) c f x b))).hom.onSort s
      ((I.actualWordStateMap (f.comp c)
        ((PolynomialRules.changeWords L.presentation c f).obj x) T p).onSort s w) =
    (letI : Algebra R T := restrictCoefficient f
     (I.actualWordStateMap c x T p).onSort s)
      ((eqToHom (actualModelAt_coefficientChange (T := T) c f x a)).hom.onSort s w)
  rw [eqToHom_map]
  simpa only [target, source, id_eq] using
    congrFun (congrFun (I.actualWordStateMap_coefficientChange (T := T) c f x p) s) w

/-- Both the source and the pulled back target maps of the full original
model comparison can be read after coefficient change, on each sort. -/
theorem actualComparison_vertex_coefficientChange [Algebra S T]
    {x y : SyntaxGroupoid (PolynomialRules.presentation L.presentation c)} (m : x ⟶ y)
    (v : Fin V.vertexCount) :
    let F := PolynomialRules.changeWords L.presentation c f
    let m' := I.actualComparisonEquiv (f.comp c) (F.obj x) (F.obj y) (F.map m)
    (m'.vertex v T).hom.hom.onSort =
      (letI : Algebra R T := restrictCoefficient f
       ((I.actualComparisonEquiv c x y m).vertex v T).hom.hom.onSort) := by
  dsimp only
  rw [I.actualComparisonEquiv_apply, I.actualComparisonEquiv_apply]
  funext s w
  cases s with
  | none => rfl
  | some s => exact PolynomialRules.changedEvaluation_onCarrier L.presentation c f m T s.down.val w

/-- The changed comparison at the end of a word commutes with the genuine
pullback on each of the source sorts. -/
theorem actualComparison_pullback_coefficientChange [Algebra S T]
    {x y : SyntaxGroupoid (PolynomialRules.presentation L.presentation c)} (m : x ⟶ y)
    {a b : Fin V.vertexCount} (p : V.Word a b) :
    let F := PolynomialRules.changeWords L.presentation c f
    let m' := I.actualComparisonEquiv (f.comp c) (F.obj x) (F.obj y) (F.map m)
    ((I.wordInterpretation p).pullbackStructureMap (m'.vertex b T).hom).onSort =
      (letI : Algebra R T := restrictCoefficient f
       ((I.wordInterpretation p).pullbackStructureMap
         ((I.actualComparisonEquiv c x y m).vertex b T).hom).onSort) := by
  funext s w
  exact congrFun (congrFun (I.actualComparison_vertex_coefficientChange (T := T) c f m b)
    ((I.wordInterpretation p).onSort s)) w

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts.Interpreted
