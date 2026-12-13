import Formal.SHIGURE.Part3.SemanticChanges.NativeRetainedTensorMergedNestedNonflat
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContextEdges
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContextComposite
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContextSimplex
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedMixedSimplex
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplexRouteComparison
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawCoefficientOrdinalComparisons
import Mathlib.CategoryTheory.Types.Basic

/-! # The original proper nonflat retained change as a raw two-edge path -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample.Indexed

open CategoryTheory TensorRealization FixedRetained

/-- Start the two-edge example of Theorem 7.7 over the rational polynomial algebra so evaluation at
zero gives a nonflat scalar change. -/
private abbrev polynomials : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (Polynomial ℚ)
/-- Extend the original fixed value data to polynomial coefficients for the retained path in Theorem
7.7. -/
private noncomputable abbrev polynomialDatum := (fixedDataChange polynomialCoefficients).obj valueData

/-- Use the degree-two equivalence of Theorem 7.7 in the supported upper context to recover
primitive records of the merged arrow followed by an identity. -/
private noncomputable abbrev polynomialPathEvaluation :=
  retainedRawPathsEquivalence identifications names (@kept) upper (@trees upper)
    polynomials polynomialDatum 2

/-- The actual original merged-sort change followed by its target identity. -/
noncomputable def originalRetainedMixedChain :
    ChangeNerveGroupoid (Total identifications upper names (@kept) (@trees upper)
      polynomials polynomialDatum) 2 :=
  ⟨ComposableArrows.mk₂ originalPolynomialTotalH (𝟙 _)⟩

/-- Recover the primitive records of the complete original chain. -/
noncomputable def originalRetainedMixedPath :=
  polynomialPathEvaluation.inverse.obj originalRetainedMixedChain

/-- The actual evaluation recovers the complete original chain, including its nonflat source and glued endpoint. -/
noncomputable def originalRetainedMixedPath_evaluation :=
  polynomialPathEvaluation.counitIso.app originalRetainedMixedChain

/-- The proper retained comparison acts on both original adjacent edges. -/
theorem original_retained_mixed_raw_adjacent (i : Fin 2) :
    type_of% (retainedRawNestedCoefficient_adjacent identifications names (@kept) inside
      (@trees lower) (@trees upper) polynomials polynomialDatum specializeAtZero originalRetainedMixedPath i) :=
  retainedRawNestedCoefficient_adjacent identifications names (@kept) inside
    (@trees lower) (@trees upper) polynomials polynomialDatum specializeAtZero originalRetainedMixedPath i

/-- The same nonflat proper-retained comparison acts on the original long composite. -/
theorem original_retained_mixed_raw_composite :
    type_of% (retainedRawNestedCoefficient_composite identifications names (@kept) inside
      (@trees lower) (@trees upper) polynomials polynomialDatum specializeAtZero
        originalRetainedMixedPath 0 2 (by decide)) :=
  retainedRawNestedCoefficient_composite identifications names (@kept) inside
    (@trees lower) (@trees upper) polynomials polynomialDatum specializeAtZero
      originalRetainedMixedPath 0 2 (by decide)

local notation "innerFaceReadout" => retainedRawSimplex_edge identifications names (@kept) upper (@trees upper)
  polynomials polynomialDatum (SimplexCategory.δ (n := 1) 1) originalRetainedMixedPath
  (0 : Fin 2) (1 : Fin 2) (by decide)

/-- The internal face of the original proper nonflat path reads its original
long edge with both evaluation comparisons at its endpoints. -/
theorem original_retained_mixed_raw_inner_face : type_of% innerFaceReadout :=
  innerFaceReadout

end SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample.Indexed

namespace SHIGURE.SemanticChanges.EvaluatedMixedSimplex.ComparisonExamples

open CategoryTheory


/-- Choose a one-object discrete source so the face test for Theorem 7.7 has an explicit inhabited
chain. -/
private abbrev Point : Type := Discrete PUnit.{1}
/-- Send the unique object to Bool by a constant functor to make a change of vertex comparison
detectable in Theorem 7.7. -/
private def mark : Point ⥤ Type := (Functor.const Point).obj Bool
/-- Use the Boolean swap on the constant functor to perturb just one degree of the comparison in
Theorem 7.7. -/
private def flip : mark ≅ mark := NatIso.ofComponents (fun _ => (Equiv.swap false true).toIso) (by
  intro x y f
  change 𝟙 Bool ≫ _ = _ ≫ 𝟙 Bool
  rw [Category.id_comp, Category.comp_id])

/-- Take identity evaluation on the point nerve so the face test in Theorem 7.7 uses the original
source chain. -/
private abbrev pointEvaluation (n : ℕ) : ChangeNerveGroupoid Point n ≌ ChangeNerveGroupoid Point n :=
  CategoryTheory.Equivalence.refl
/-- Take identity evaluation on the nerve of types to detect the Boolean swap directly in the target
of Theorem 7.7. -/
private abbrev boolEvaluation (n : ℕ) : ChangeNerveGroupoid Type n ≌ ChangeNerveGroupoid Type n :=
  CategoryTheory.Equivalence.refl
/-- Apply the constant Boolean functor vertexwise to provide the two identical transport routes
tested in Theorem 7.7. -/
private abbrev action (n : ℕ) := changeNerveMap mark n
/-- Use identity evaluations to give the unchanged transport square for the face comparison in
Theorem 7.7. -/
private abbrev read (n : ℕ) : action n ⋙ (boolEvaluation n).functor ≅ (pointEvaluation n).functor ⋙ action n :=
  Iso.refl _
/-- Select the zeroth coface from degree zero to one to test how the perturbed comparison restricts
to a vertex in Theorem 7.7. -/
private abbrev face : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 := SimplexCategory.δ 0
/-- Take the constant one-edge chain at the unique point to witness failure of the face equation in
Theorem 7.7. -/
private def pointPath : ChangeNerveGroupoid Point 1 :=
  ⟨(Functor.const (Fin 2)).obj (Discrete.mk PUnit.unit)⟩

/-- Postcompose a given comparison with the Boolean swap only in degree zero to test the need for
face compatibility in Theorem 7.7. -/
private def changeAtZero (good : ∀ n, action n ≅ action n) (n : ℕ) : action n ≅ action n :=
  if n = 0 then good n ≪≫ changeNerveMapIso flip n else good n

/-- Keep the comparison on one-edge chains unchanged so the test of Theorem 7.7 isolates its altered
vertex component. -/
private theorem changeAtZero_one (good : ∀ n, action n ≅ action n) : changeAtZero good 1 = good 1 := by
  simp only [changeAtZero, Nat.one_ne_zero, if_false]

/-- Cancel a common invertible suffix from two pasted comparisons to isolate the vertex equation in
the test of Theorem 7.7. -/
private theorem cancelRightIso {C : Type*} [Category C] {A B C' : C} {a b : A ≅ B} {tail : B ≅ C'}
    (h : a ≪≫ tail = b ≪≫ tail) : a = b :=
  Iso.ext ((cancel_mono tail.hom).mp (congrArg Iso.hom h))

/-- Evaluate the selected face on the constant path at false to detect the added degree-zero swap in
the test of Theorem 7.7. -/
private theorem changedFace_ne (good : ∀ n, action n ≅ action n) :
    Functor.isoWhiskerLeft (evaluatedSimplexMap pointEvaluation face) (changeAtZero good 0) ≠
      Functor.isoWhiskerLeft (evaluatedSimplexMap pointEvaluation face) (good 0) := by
  intro h
  let r := evaluatedSimplexMap pointEvaluation face
  let g := Functor.isoWhiskerLeft r (good 0)
  let bad := Functor.isoWhiskerLeft r (changeNerveMapIso flip 0)
  have changed : g ≪≫ bad = g := by
    simpa only [changeAtZero, if_pos rfl, Functor.isoWhiskerLeft_trans] using h
  have unchanged : bad = Iso.refl _ := by
    apply Iso.ext
    apply (cancel_epi g.hom).mp
    rw [Iso.refl_hom, Category.comp_id]
    exact congrArg Iso.hom changed
  have values := congrArg (fun e => ((e.hom.app pointPath).iso.app (0 : Fin 1)).hom false) unchanged
  change true = false at values
  exact Bool.noConfusion values

/-- Use the identity of the constant Boolean functor to supply a coherent comparison before the
degree-zero perturbation in Theorem 7.7. -/
private abbrev ordinaryGood := evaluatedTransportComparison pointEvaluation boolEvaluation (Iso.refl mark) action action read read

/-- A comparison that exchanges the two values only at degree zero fails along a
face of an inhabited chain. The same change is detected by both raw ordinal laws. -/
theorem changedComparison_fails_raw_laws :
    ¬ EvaluatedTransportComparisonSimplexLaw pointEvaluation boolEvaluation action action read read
      (changeAtZero ordinaryGood) face ∧
    ¬ EvaluatedTransportRouteComparisonSimplexLaw pointEvaluation boolEvaluation (𝟭 Point) mark (𝟭 Point) mark
      action action read read (changeAtZero ordinaryGood) face := by
  have fails : ¬ EvaluatedTransportComparisonSimplexLaw pointEvaluation boolEvaluation action action read read
      (changeAtZero ordinaryGood) face := by
    intro h
    let s := evaluatedSimplexMap pointEvaluation face
    let t := evaluatedSimplexMap boolEvaluation face
    let q := evaluatedSimplexMap_naturality pointEvaluation boolEvaluation mark action read face
    have ordinary := evaluatedTransportComparison_simplex pointEvaluation boolEvaluation (Iso.refl mark) action action read read face
    change q ≪≫ Functor.isoWhiskerRight (ordinaryGood 1) t =
      Functor.isoWhiskerLeft s (ordinaryGood 0) ≪≫ q at ordinary
    change q ≪≫ Functor.isoWhiskerRight (changeAtZero ordinaryGood 1) t =
      Functor.isoWhiskerLeft s (changeAtZero ordinaryGood 0) ≪≫ q at h
    rw [changeAtZero_one] at h
    exact changedFace_ne ordinaryGood (cancelRightIso (h.symm.trans ordinary))
  exact ⟨fails, fun h => fails h⟩

/-- Insert identity transport on the point nerve as the first stage of the mixed comparison test in
Theorem 7.7. -/
private abbrev deferStep (n : ℕ) := 𝟭 (ChangeNerveGroupoid Point n)
/-- Identify the inserted identity stage with its evaluation by reflexivity to test the mixed
pasting law of Theorem 7.7. -/
private abbrev deferRead (n : ℕ) : deferStep n ≅ (pointEvaluation n).functor ⋙ changeNerveMap (𝟭 Point) n :=
  Iso.refl _
/-- The same single-degree swap fails for the mixed comparison in the common
semantic target, on the same inhabited source and selected face. -/
theorem changedComparison_fails_mixed_law :
    ∃ good : ∀ n, action n ≅ action n,
      Commutes pointEvaluation (𝟭 Point) mark (𝟭 Point) mark deferStep deferRead good face ∧
      ¬ Commutes pointEvaluation (𝟭 Point) mark (𝟭 Point) mark deferStep deferRead (changeAtZero good) face := by
  have positive : ∃ good : ∀ n, action n ≅ action n,
      Commutes pointEvaluation (𝟭 Point) mark (𝟭 Point) mark deferStep deferRead good face :=
    ⟨_, commutes_pasting pointEvaluation (𝟭 Point) mark (𝟭 Point) mark deferStep deferRead (Iso.refl _) face⟩
  obtain ⟨good, known⟩ := positive
  refine ⟨good, known, fun broken => changedFace_ne good ?_⟩
  exact Commutes.whiskerLeft_eq broken known (changeAtZero_one good)

/-- The same swap on the inhabited path fails when a composite route is compared
with a single direct transport. -/
theorem changedComparison_fails_composite_law :
    ¬ EvaluatedTransportCompositeSimplexLaw pointEvaluation boolEvaluation (𝟭 Point) mark mark
      action action read read (changeAtZero ordinaryGood) face :=
  changedComparison_fails_raw_laws.1

end SHIGURE.SemanticChanges.EvaluatedMixedSimplex.ComparisonExamples
