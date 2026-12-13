import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramQuotes
import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonNormalForms

/-! # Whole Hpoly syntax, word normal forms and evaluation equivalence

Definition 8.5's actual arithmetic/assembly rules are equipped with the
identity, product and inverse generating relations on every shared GL
comparison. The previously proved word normalization supplies full
faithfulness; actual whole-object quotes supply essential surjectivity.
Composing with the original matrix/native Hom equivalence recovers all
independent finite-diagram objects and all their native comparisons.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- Expose the existing whole coefficient-candidate groupoid through the
actual RuleData output projection for comparison-word construction. -/
instance wholeDiagramRulesOutputGroupoid :
    Groupoid.{u} ((wholeDiagramRules P R).Data (diagramRuleShape P).outputType) := by
  change Groupoid (CandidateDiagram P R)
  infer_instance

/-- The actual Hpoly comparison presentation uses every whole shared GL
arrow and precisely the original identity/product/inverse generators. -/
def wholeDiagramPresentation : RulePresentation (wholeDiagramRules P R) :=
  recordComparisonPresentation (wholeDiagramRules P R)

/-- A canonical generated syntax object for each complete original candidate. -/
def wholeDiagramSyntaxObject (c : CandidateDiagram P R) :
    SyntaxGroupoid (wholeDiagramPresentation P (R := R)) :=
  (CategoryTheory.Quotient.functor (RecordComparisonRelation (wholeDiagramRules P R))).obj
    ((Quiver.FreeGroupoid.of
      (RuleVertex (RuleComparisonGraph.recordArrows (wholeDiagramRules P R)))).obj
        ⟨wholeDiagramQuoteCandidate P c⟩)

/-- Evaluation of the actual quoted syntax object recovers every original
coefficient, matrix, parameter and inverse-unit entry at once. -/
theorem wholeDiagramSyntaxObject_evaluation (c : CandidateDiagram P R) :
    (recordComparisonEvaluation (wholeDiagramRules P R)).obj (wholeDiagramSyntaxObject P c) = c :=
  wholeDiagramQuoteCandidate_eval P c

/-- The actual generated-word functor to all coefficient candidates. -/
def wholeDiagramNormalFormFunctor :
    SyntaxGroupoid (wholeDiagramPresentation P (R := R)) ⥤ CandidateDiagram P R :=
  recordComparisonEvaluation (wholeDiagramRules P R)

/-- Every generated arrow reduces to the one generator labelled by its
full original shared matrix comparison. The relation is not evaluation equality. -/
theorem wholeDiagram_comparison_normalForm
    {x y : SyntaxGroupoid (wholeDiagramPresentation P (R := R))} (f : x ⟶ y) :
    f = (CategoryTheory.Quotient.functor
        (RecordComparisonRelation (wholeDiagramRules P R))).map
      (recordComparisonWord (wholeDiagramRules P R) x.as y.as
        ((wholeDiagramNormalFormFunctor P).map f)) :=
  recordComparison_normalForm (wholeDiagramRules P R) f

/-- Full faithfulness is derived by the actual all-generator word reduction. -/
def wholeDiagramNormalFormFullyFaithful :
    (wholeDiagramNormalFormFunctor P (R := R)).FullyFaithful :=
  recordComparisonEvaluationFullyFaithful (wholeDiagramRules P R)

/-- Real arithmetic/assembly quotes, rather than an object-generation
premise, supply every original normal-form candidate object. -/
instance : (wholeDiagramNormalFormFunctor P (R := R)).IsEquivalence where
  faithful := (wholeDiagramNormalFormFullyFaithful P).faithful
  full := (wholeDiagramNormalFormFullyFaithful P).full
  essSurj := ⟨fun c => ⟨wholeDiagramSyntaxObject P c,
    ⟨eqToIso (wholeDiagramSyntaxObject_evaluation P c)⟩⟩⟩

/-- The actual rule-generated groupoid is equivalent to the complete
normal-form candidate groupoid, including all original shared GL comparisons. -/
def wholeDiagramNormalFormEquivalence :
    SyntaxGroupoid (wholeDiagramPresentation P (R := R)) ≌ CandidateDiagram P R :=
  (wholeDiagramNormalFormFunctor P).asEquivalence

/-- The actual Hpoly evaluation functor into independent native whole diagrams. -/
def wholeDiagramEvaluation :
    SyntaxGroupoid (wholeDiagramPresentation P (R := R)) ⥤ SemanticDiagram P R :=
  wholeDiagramNormalFormFunctor P ⋙ candidateDiagramEvaluation

/-- All generated comparison words and all independent native comparisons
are recovered by composing the proved two full-Hom correspondences. -/
def wholeDiagramEvaluationFullyFaithful :
    (wholeDiagramEvaluation P (R := R)).FullyFaithful :=
  (wholeDiagramNormalFormFullyFaithful P).comp candidateDiagramEvaluationFullyFaithful

/-- The full native Hom correspondence retains arbitrary vertices and every
incident-edge occurrence of each shared native isomorphism. -/
def wholeDiagramNativeHomEquiv
    (x y : SyntaxGroupoid (wholeDiagramPresentation P (R := R))) :
    (x ⟶ y) ≃ ((wholeDiagramEvaluation P).obj x ⟶ (wholeDiagramEvaluation P).obj y) :=
  (wholeDiagramEvaluationFullyFaithful P).homEquiv

/-- Whole semantic recovery at the literal generated object. -/
theorem wholeDiagramSyntaxObject_toCandidate (D : SemanticDiagram P R) :
    (wholeDiagramEvaluation P).obj (wholeDiagramSyntaxObject P D.toCandidate) = D := by
  change ((recordComparisonEvaluation (wholeDiagramRules P R)).obj
    (wholeDiagramSyntaxObject P D.toCandidate)).toSemantic = D
  rw [wholeDiagramSyntaxObject_evaluation, D.toCandidate_toSemantic]

/-- The actual independent object quote and all-native Hom recovery give
an equivalence without any completeness, faithfulness or image premise. -/
instance : (wholeDiagramEvaluation P (R := R)).IsEquivalence where
  faithful := (wholeDiagramEvaluationFullyFaithful P).faithful
  full := (wholeDiagramEvaluationFullyFaithful P).full
  essSurj := ⟨fun D => ⟨wholeDiagramSyntaxObject P D.toCandidate,
    ⟨eqToIso (wholeDiagramSyntaxObject_toCandidate P D)⟩⟩⟩

/-- Theorem 8.6 at a fixed translation index: actual arithmetic and comparison
syntax evaluates equivalently to the independent whole finite-diagram groupoid. -/
def wholeDiagramEvaluationEquivalence :
    SyntaxGroupoid (wholeDiagramPresentation P (R := R)) ≌ SemanticDiagram P R :=
  (wholeDiagramEvaluation P).asEquivalence

end SHIGURE.ConstrainedChanges
