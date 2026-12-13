import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedNaturality
import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonMatrixExamples

/-! # An actual cross-index comparison subject to vertex Laws -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLawExample

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedMixedFixture PolynomialIndexedMixedIndex PolynomialIndexedMixedNativeExample
  DiagramLaws

/-- Use the original two-index groupoid, including its false-to-true arrow. -/
def twoIndices : Groupoid.{0} Bool :=
  twoIndexGroupoid

attribute [local instance] twoIndices

/-- Impose x + x = n x at the original sort selected by the translation index. -/
def tests (n : ℤ) (i : Bool) : DiagramLaws (spec i) where
  Name _ := Unit
  finite _ := inferInstance
  law _ _ := ⟨[i], i, .add (.var .here) (.var .here), .smul n (.var .here)⟩

/-- The same coefficient works on both original rank-one diagrams. -/
theorem two_holds (i : Bool) : (tests 2 i).Holds (diagram i) := by
  intro v _ S _ _ x
  funext j
  change x .here j + x .here j = algebraMap ℤ S (algebraMap ℤ ℤ 2) * x .here j
  simp [two_mul]

/-- Changing only the scalar is detected on either diagram. -/
theorem one_fails (i : Bool) : ¬ (tests 1 i).Holds (diagram i) := by
  intro h
  have e := congrFun (h false () ℤ ⟨fun _ _ => 1⟩) 0
  change (1 : ℤ) + 1 = algebraMap ℤ ℤ (algebraMap ℤ ℤ 1) * 1 at e
  norm_num at e

/-- Use all native comparisons in the original two-index example. -/
def original : Groupoid (IndexedSemanticDiagram spec (R := ℤ)) :=
  indexedSemanticGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex

attribute [local instance] original

/-- The source and target carry their own scalar Law at different sorts. -/
def withTests (i : Bool) : (indexedModels (R := ℤ) (tests 2) originalIndex).FullSubcategory :=
  ⟨⟨i, diagram i⟩, two_holds i⟩

/-- The original comparison over the nonidentity index arrow passes unchanged. -/
def mixed : withTests false ⟶ withTests true :=
  ObjectProperty.homMk mixedNativeComparison

/-- The full mixed comparison is in the image of the syntax evaluation,
up to the equivalence on endpoints, with its given index arrow. -/
theorem mixed_recovered :
    let F := (indexedEvaluation (R := ℤ) (tests 2) originalIndex).functor
    ∃ (X Y : _) (a : X ⟶ Y) (e : F.obj X ≅ withTests false) (d : F.obj Y ≅ withTests true),
      e.inv ≫ F.map a ≫ d.hom = mixed := by
  let E := indexedEvaluation (R := ℤ) (tests 2) originalIndex
  refine ⟨E.inverse.obj _, E.inverse.obj _, E.inverse.map mixed,
    E.counitIso.app _, E.counitIso.app _, ?_⟩
  exact E.counitIso.inv.naturality_assoc mixed _ |>.symm.trans (by simp)

end SHIGURE.ConstrainedChanges.DiagramLawExample
