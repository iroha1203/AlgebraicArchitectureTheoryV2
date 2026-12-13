import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramNormalForms
import Formal.SHIGURE.Part3.ConstrainedChanges.RuleExpressionSubstitution
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramRuleTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonTransport

/-! # Indexed whole polynomial normal forms and coefficient transport

The original Pi grammar, all-object/all-Hom evaluation and arbitrary coefficient
transport share their existing original index, native vertex maps and full GLs.
All coefficient model, edge and marking data is read from the same original Pi.

Implementation notes: the named transparent equality formulas retain their full
original GL equations and explicit reflexive bridges. Their representation and
the deliberate implementation barriers prevent repeated expansion of actual
polynomial records during kernel checking.
-/

universe u
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-! # Arithmetic rule trees with their original translation index

Each fiber keeps its literal whole-diagram grammar. A unary tagging rule
retains the original translation index at the common output type. No whole
candidate, semantic comparison or equivalence is a rule parameter.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {I : Type u}
  (P : I → PolynomialDiagramSpec k)

/-- Intermediate types keep both the index and the original grammar type. -/
abbrev IndexedDiagramRuleType := Option (Σ i, DiagramRuleType (P i))

/-- Original arithmetic rules and a unary index-retaining root. -/
abbrev IndexedDiagramRule := (Σ i, DiagramRule (P i)) ⊕ I

/-- A common output type for the actual indexed finite arithmetic trees. -/
def indexedDiagramRuleShape : RuleShape.{u} where
  TypeName := IndexedDiagramRuleType P
  outputType := none
  Rule := IndexedDiagramRule P
  arity
    | .inl ⟨i, r⟩ => (diagramRuleShape (P i)).arity r
    | .inr _ => 1
  inputType
    | .inl ⟨i, r⟩, j => some ⟨i, (diagramRuleShape (P i)).inputType r j⟩
    | .inr i, _ => some ⟨i, none⟩
  resultType
    | .inl ⟨i, r⟩ => some ⟨i, (diagramRuleShape (P i)).resultType r⟩
    | .inr _ => none

variable (R : Type u) [CommRing R] [Algebra k R]

/-- Indexed whole candidates remain original coefficient arrays and equations. -/
abbrev IndexedDiagramCandidate := Σ i, CandidateDiagram (P i) R

/-- The fiber data and all individual arithmetic parameters are unchanged. -/
def indexedDiagramRules : RuleData (indexedDiagramRuleShape P) where
  Data
    | some ⟨i, t⟩ => (wholeDiagramRules (P i) R).Data t
    | none => IndexedDiagramCandidate P R
  Parameter
    | .inl ⟨i, r⟩ => (wholeDiagramRules (P i) R).Parameter r
    | .inr _ => PUnit
  domain
    | .inl ⟨i, r⟩ => (wholeDiagramRules (P i) R).domain r
    | .inr _ => Set.univ
  interpret
    | .inl ⟨i, r⟩, x => (wholeDiagramRules (P i) R).interpret r x
    | .inr i, x => ⟨i, x.val.2 ⟨0, by change 0 < 1; decide⟩⟩

/-- The original primitive rule is a single tagged node with exactly its
original typed placeholders and parameter. -/
def indexedDiagramSubstitution (i : I) :
    RuleExpressionSubstitution (wholeDiagramRules (P i) R) (indexedDiagramRules P R) where
  onType t := some ⟨i, t⟩
  rule r p := OpenRuleExpr.app (R := indexedDiagramRules P R)
    (Sum.inl ⟨i, r⟩) p (fun j => OpenRuleExpr.var j)

/-- Each embedded primitive has its literal original domain and value. -/
theorem indexedDiagramSubstitution_sound (i : I) :
    RuleExpressionSubstitutionSound (indexedDiagramSubstitution P R i) (fun _ x => x) := by
  intro r p values defined
  exact OpenRuleEvaluates.app (R := indexedDiagramRules P R) (Sum.inl ⟨i, r⟩) p
    (fun j => OpenRuleExpr.var j) values (fun j => OpenRuleEvaluates.var j) defined

/-- Embed every node of the original arithmetic tree using the existing
typed expression substitution, without a completed candidate parameter. -/
def indexedDiagramExpression (i : I) {t : DiagramRuleType (P i)}
    (e : RuleExpr (wholeDiagramRules (P i) R) t) :
    RuleExpr (indexedDiagramRules P R) (some ⟨i, t⟩) :=
  (indexedDiagramSubstitution P R i).expression e

/-- The original domain checks and evaluation at every node are retained. -/
theorem indexedDiagramExpression_evaluates (i : I)
    {t : DiagramRuleType (P i)} {e : RuleExpr (wholeDiagramRules (P i) R) t}
    {x : (wholeDiagramRules (P i) R).Data t} (h : RuleEvaluates e x) :
    RuleEvaluates (R := indexedDiagramRules P R) (indexedDiagramExpression P R i e) x :=
  (indexedDiagramSubstitution P R i).expression_evaluates (fun _ x => x)
    (indexedDiagramSubstitution_sound P R i) h

/-- The unary root records the index of the same original quoted tree. -/
def indexedDiagramQuote (c : IndexedDiagramCandidate P R) :
    RuleExpr (indexedDiagramRules P R) none :=
  RuleExpr.app (R := indexedDiagramRules P R) (Sum.inr c.1) PUnit.unit
    (fun _ => indexedDiagramExpression P R c.1
      (wholeDiagramQuoteCandidate (P c.1) c.2).val)

/-- Whole arithmetic quotation generates every indexed original candidate. -/
theorem indexedDiagramQuote_evaluates (c : IndexedDiagramCandidate P R) :
    RuleEvaluates (R := indexedDiagramRules P R) (indexedDiagramQuote P R c) c := by
  have fiber := (wholeDiagramQuoteCandidate (P c.1) c.2).evaluates
  rw [wholeDiagramQuoteCandidate_eval] at fiber
  exact RuleEvaluates.app (R := indexedDiagramRules P R) (Sum.inr c.1) PUnit.unit _
    (fun _ => c.2) (fun _ => indexedDiagramExpression_evaluates P R c.1 fiber) (Set.mem_univ _)

/-- The actual indexed quote is a defined rule candidate. -/
def indexedDiagramQuoteCandidate (c : IndexedDiagramCandidate P R) :
    RuleCandidate (indexedDiagramRules P R) none :=
  ⟨indexedDiagramQuote P R c, c, indexedDiagramQuote_evaluates P R c⟩

/-- Evaluation recovers both the translation index and every original entry. -/
theorem indexedDiagramQuoteCandidate_eval (c : IndexedDiagramCandidate P R) :
    (indexedDiagramQuoteCandidate P R c).eval = c :=
  ((indexedDiagramQuoteCandidate P R c).eval_eq_iff c).mpr (indexedDiagramQuote_evaluates P R c)

section Coefficients

variable {S : Type u} [CommRing S] [Algebra k S]

/-- Entrywise coefficient change retains the original translation index. -/
def indexedDiagramCoefficientData (f : R →ₐ[k] S) :
    (t : IndexedDiagramRuleType P) →
      (indexedDiagramRules P R).Data t → (indexedDiagramRules P S).Data t
  | some ⟨i, t⟩, x => (wholeDiagramCoefficientRuleMap (P := P i) f).onData t x
  | none, c => ⟨c.1, c.2.mapCoefficients f⟩

/-- Each actual tagged arithmetic rule uses its existing coefficient action;
the unary root preserves its original index and original single input. -/
def indexedDiagramCoefficientRuleMap (f : R →ₐ[k] S) :
    RuleMap (indexedDiagramRules P R) (indexedDiagramRules P S) where
  onData := indexedDiagramCoefficientData P R f
  onParameter
    | .inl ⟨i, r⟩, p => (wholeDiagramCoefficientRuleMap (P := P i) f).onParameter r p
    | .inr _, p => p
  domain_mem r x := by
    cases r with
    | inl r =>
        rcases r with ⟨i, r⟩
        exact (wholeDiagramCoefficientRuleMap (P := P i) f).domain_mem r x
    | inr i => exact Set.mem_univ _
  interpret_comm r x := by
    cases r with
    | inl r =>
        rcases r with ⟨i, r⟩
        exact (wholeDiagramCoefficientRuleMap (P := P i) f).interpret_comm r x
    | inr i => rfl

/-- Coefficient change acts on the same original indexed expression tree and
recovers all entries, including the unchanged original translation index. -/
theorem indexedDiagramCoefficientRuleMap_candidate (f : R →ₐ[k] S)
    (e : RuleCandidate (indexedDiagramRules P R) none) :
    ((indexedDiagramCoefficientRuleMap P R f).candidate e).eval =
      ⟨e.eval.1, e.eval.2.mapCoefficients f⟩ :=
  (indexedDiagramCoefficientRuleMap P R f).eval_candidate e

end Coefficients

section Comparisons

variable [Groupoid.{u} (IndexedDiagramCandidate P R)]

/-- The common output keeps the independently constructed indexed groupoid. -/
instance indexedDiagramRulesOutputGroupoid :
    Groupoid.{u} ((indexedDiagramRules P R).Data (indexedDiagramRuleShape P).outputType) := by
  change Groupoid (IndexedDiagramCandidate P R)
  infer_instance

/-- All indexed comparison generators use the same identity/product/inverse
relations as the original whole-diagram comparison words. -/
def indexedDiagramPresentation : RulePresentation (indexedDiagramRules P R) :=
  recordComparisonPresentation (indexedDiagramRules P R)

/-- Evaluation retains the original translation index in every object and Hom. -/
def indexedDiagramNormalFormFunctor :
    SyntaxGroupoid (indexedDiagramPresentation P R) ⥤ IndexedDiagramCandidate P R :=
  recordComparisonEvaluation (indexedDiagramRules P R)

/-- The literal indexed arithmetic quote determines a syntax object. -/
def indexedDiagramSyntaxObject (c : IndexedDiagramCandidate P R) :
    SyntaxGroupoid (indexedDiagramPresentation P R) :=
  (CategoryTheory.Quotient.functor (RecordComparisonRelation (indexedDiagramRules P R))).obj
    ((Quiver.FreeGroupoid.of
      (RuleVertex (RuleComparisonGraph.recordArrows (indexedDiagramRules P R)))).obj
        ⟨indexedDiagramQuoteCandidate P R c⟩)

/-- Arithmetic evaluation recovers the original index and entire candidate. -/
theorem indexedDiagramSyntaxObject_evaluation (c : IndexedDiagramCandidate P R) :
    (indexedDiagramNormalFormFunctor P R).obj (indexedDiagramSyntaxObject P R c) = c :=
  indexedDiagramQuoteCandidate_eval P R c

/-- Every indexed comparison word has its original single-label normal form. -/
theorem indexedDiagram_comparison_normalForm
    {x y : SyntaxGroupoid (indexedDiagramPresentation P R)} (f : x ⟶ y) :
    f = (CategoryTheory.Quotient.functor
        (RecordComparisonRelation (indexedDiagramRules P R))).map
      (recordComparisonWord (indexedDiagramRules P R) x.as y.as
        ((indexedDiagramNormalFormFunctor P R).map f)) :=
  recordComparison_normalForm (indexedDiagramRules P R) f

/-- Full faithfulness follows from word reduction for all indexed labels. -/
def indexedDiagramNormalFormFullyFaithful :
    (indexedDiagramNormalFormFunctor P R).FullyFaithful :=
  recordComparisonEvaluationFullyFaithful (indexedDiagramRules P R)

/-- All indexed Hom sets are recovered in both directions by the same
arithmetic evaluation, without a full-faithfulness premise. -/
def indexedDiagramHomEquiv (x y : SyntaxGroupoid (indexedDiagramPresentation P R)) :
    (x ⟶ y) ≃
      ((indexedDiagramNormalFormFunctor P R).obj x ⟶
        (indexedDiagramNormalFormFunctor P R).obj y) :=
  (indexedDiagramNormalFormFullyFaithful P R).homEquiv

/-- Actual indexed quotes supply essential surjectivity on all candidates. -/
instance : (indexedDiagramNormalFormFunctor P R).IsEquivalence where
  faithful := (indexedDiagramNormalFormFullyFaithful P R).faithful
  full := (indexedDiagramNormalFormFullyFaithful P R).full
  essSurj := ⟨fun c => ⟨indexedDiagramSyntaxObject P R c,
    ⟨eqToIso (indexedDiagramSyntaxObject_evaluation P R c)⟩⟩⟩

/-- The actual indexed arithmetic presentation and the full indexed
normal-form groupoid are equivalent, using the derived word normal forms. -/
def indexedDiagramNormalFormEquivalence :
    SyntaxGroupoid (indexedDiagramPresentation P R) ≌ IndexedDiagramCandidate P R :=
  (indexedDiagramNormalFormFunctor P R).asEquivalence

end Comparisons

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- Independent original whole diagrams retain their specified translation index. -/
abbrev IndexedSemanticDiagram := Σ i, SemanticDiagram (P i) R

/-- The original whole coefficient record is evaluated without changing its index. -/
def indexedCandidateObject (c : IndexedDiagramCandidate P R) : IndexedSemanticDiagram P (R := R) :=
  ⟨c.1, c.2.toSemantic⟩

/-- Original all-algebra extraction reads every coefficient, edge, fixed,
parameter and unit condition at the same original index. -/
def indexedSemanticCandidate (D : IndexedSemanticDiagram P (R := R)) : IndexedDiagramCandidate P R :=
  ⟨D.1, D.2.toCandidate⟩

omit [Groupoid I] in
/-- All original independent object data returns after coefficient extraction. -/
theorem indexedSemanticCandidate_object (D : IndexedSemanticDiagram P (R := R)) :
    indexedCandidateObject (R := R) P (indexedSemanticCandidate (R := R) P D) = D :=
  congrArg (fun d : SemanticDiagram (P D.1) R => (⟨D.1, d⟩ : IndexedSemanticDiagram P (R := R)))
    D.2.toCandidate_toSemantic

omit [Groupoid I] in
/-- Every original coefficient and retained inverse entry returns. -/
theorem indexedCandidateObject_candidate (c : IndexedDiagramCandidate P R) :
    indexedSemanticCandidate (R := R) P (indexedCandidateObject (R := R) P c) = c :=
  congrArg (fun d : CandidateDiagram (P c.1) R => (⟨c.1, d⟩ : IndexedDiagramCandidate P R))
    c.2.toSemantic_toCandidate

/-- The exact prescribed original rank equality used by the native/GL correspondence. -/
private abbrev indexedOriginalRanks :=
  original_rank_comparison (R := R) (P := P) (Q := Q) (same := same) (T := T.theory) T.rank_map

/-- The independent native groupoid is constructed from the original Pi,
the original index, and all four original declaration-point families. -/
def indexedSemanticGroupoid : Groupoid (IndexedSemanticDiagram P (R := R)) :=
  PolynomialIndexedNativeComparisons.groupoid
    (OriginalTheoryIndex.toTheoryIndex (P := P) (Q := Q) (same := same) T.theory)
    (T.nativeData (R := R))

/-- The candidate groupoid has original full GL Hom data; all laws are
derived at the same original index and same independent semantic objects. -/
def indexedCandidateGroupoid : Groupoid.{u} (IndexedDiagramCandidate P R) :=
  PolynomialIndexedMatrixComparisons.candidateGroupoid (R := R)
    (OriginalTheoryIndex.toTheoryIndex (P := P) (Q := Q) (same := same) T.theory)
    (T.nativeData (R := R)) (indexedOriginalRanks (R := R) P Q same T)
    (IndexedDiagramCandidate P R) (indexedCandidateObject (R := R) P)

section Evaluation

/-- Evaluate every arbitrary indexed GL Hom to its independent native Hom. -/
def indexedCandidateEvaluation :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    IndexedDiagramCandidate P R ⥤ IndexedSemanticDiagram P (R := R) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact PolynomialIndexedMatrixComparisons.candidateEvaluation (R := R)
    (OriginalTheoryIndex.toTheoryIndex (P := P) (Q := Q) (same := same) T.theory)
    (T.nativeData (R := R)) (indexedOriginalRanks (R := R) P Q same T)
    (IndexedDiagramCandidate P R) (indexedCandidateObject (R := R) P)

/-- All original index arrows and full native Hom sets are recovered from
the explicit original GL data, without a full-faithfulness premise. -/
def indexedCandidateEvaluationFullyFaithful :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    (indexedCandidateEvaluation (R := R) P Q same T).FullyFaithful := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact PolynomialIndexedMatrixComparisons.candidateEvaluationFullyFaithful (R := R)
    (OriginalTheoryIndex.toTheoryIndex (P := P) (Q := Q) (same := same) T.theory)
    (T.nativeData (R := R)) (indexedOriginalRanks (R := R) P Q same T)
    (IndexedDiagramCandidate P R) (indexedCandidateObject (R := R) P)

/-- The original all-object inverse discharges essential surjectivity of
the same indexed candidate evaluation. -/
instance :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    (indexedCandidateEvaluation (R := R) P Q same T).IsEquivalence := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact {
    faithful := (indexedCandidateEvaluationFullyFaithful (R := R) P Q same T).faithful
    full := (indexedCandidateEvaluationFullyFaithful (R := R) P Q same T).full
    essSurj := ⟨fun D => ⟨indexedSemanticCandidate (R := R) P D,
      ⟨eqToIso (indexedSemanticCandidate_object (R := R) P D)⟩⟩⟩ }

/-- The original indexed full-GL candidate groupoid and independent native
whole diagrams are equivalent by the derived all-object/all-Hom recovery. -/
def indexedCandidateEvaluationEquivalence :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    IndexedDiagramCandidate P R ≌ IndexedSemanticDiagram P (R := R) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact (indexedCandidateEvaluation (R := R) P Q same T).asEquivalence

/-- The same tagged arithmetic trees evaluate to every independent original
diagram, with the actual constructed indexed GL groupoid as output. -/
def indexedDiagramEvaluation :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    SyntaxGroupoid (indexedDiagramPresentation P R) ⥤ IndexedSemanticDiagram P (R := R) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact (@indexedDiagramNormalFormFunctor k inferInstance I P R inferInstance inferInstance
    (indexedCandidateGroupoid P Q same T)) ⋙ indexedCandidateEvaluation (R := R) P Q same T

/-- Every indexed comparison word and every independent native Hom are
recovered through this same arithmetic evaluation. -/
def indexedDiagramEvaluationFullyFaithful :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    (indexedDiagramEvaluation (R := R) P Q same T).FullyFaithful := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact (@indexedDiagramNormalFormFullyFaithful k inferInstance I P R inferInstance inferInstance
    (indexedCandidateGroupoid P Q same T)).comp
    (indexedCandidateEvaluationFullyFaithful (R := R) P Q same T)

/-- The full Hom bijection includes the original specified index arrow and
all full forward/inverse vertex matrices between arbitrary indices. -/
def indexedDiagramNativeHomEquiv :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    (x y : SyntaxGroupoid (indexedDiagramPresentation P R)) →
      (x ⟶ y) ≃ ((indexedDiagramEvaluation (R := R) P Q same T).obj x ⟶
        (indexedDiagramEvaluation (R := R) P Q same T).obj y) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  intro x y
  exact (indexedDiagramEvaluationFullyFaithful (R := R) P Q same T).homEquiv

/-- Actual tagged quotes recover the whole original independent object. -/
theorem indexedDiagramSyntaxObject_toCandidate (D : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    (indexedDiagramEvaluation (R := R) P Q same T).obj
      (indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D)) = D := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  change indexedCandidateObject (R := R) P ((indexedDiagramNormalFormFunctor P R).obj
    (indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D))) = D
  rw [indexedDiagramSyntaxObject_evaluation]
  exact indexedSemanticCandidate_object (R := R) P D

/-- Theorem 8.6 across the original specified indices: actual arithmetic
and comparison words evaluate equivalently to all original native objects
and all original cross-index comparisons. -/
def indexedDiagramEvaluationEquivalence :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    SyntaxGroupoid (indexedDiagramPresentation P R) ≌ IndexedSemanticDiagram P (R := R) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact (indexedDiagramNormalFormEquivalence P R).trans (indexedCandidateEvaluationEquivalence (R := R) P Q same T)

end Evaluation

end SHIGURE.ConstrainedChanges


/-! # Arbitrary coefficients on the original indexed total comparison

The total functor below is the original strong transformation of
`polynomialCoefficientFamily`. Its state action includes the original χ;
functoriality uses its original η and κ. Original diagram objects are the
existing literal coefficient records, and are compared with scalar restriction
by the already proved model and generator readouts.
-/

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The original strong coefficient transformation acts on every native
theory-changing arrow, including nonflat coefficient maps. -/
def totalFunctor (b : R →+* S) :
    TotalCategory (polynomialTotalSemantics R) ⥤
      TotalCategory (polynomialTotalSemantics S) :=
  Pseudofunctor.CoGrothendieck.map
    (polynomialCoefficientFamily.map (CommRingCat.ofHom b).toLoc)

/-- Projection lemma for Theorem 8.6, step 5. Entrywise scalar transport leaves the comparison over
its given quotient theory arrow. -/
theorem totalFunctor_base (b : R →+* S)
    {X Y : TotalCategory (polynomialTotalSemantics R)} (a : X ⟶ Y) :
    ((totalFunctor b).map a).base = a.base := rfl

/-- Scalar restriction retains the entire original rank family. -/
theorem totalFunctor_rank (b : R →+* S)
    (X : TotalCategory (polynomialTotalSemantics R)) :
    ((totalFunctor b).obj X).fiber.1 = X.fiber.1 := rfl

/-- The total map uses the original χ after changing the original state map. -/
theorem totalFunctor_state (b : R →+* S)
    {X Y : TotalCategory (polynomialTotalSemantics R)} (a : X ⟶ Y) :
    ((totalFunctor b).map a).fiber =
      (polynomialCoefficientFamily.coefficientChange (CommRingCat.ofHom b) X.base).map a.fiber ≫
        (polynomialCoefficientFamily.interchange (CommRingCat.ofHom b) a.base).hom.app Y.fiber := rfl

/-- On each target coefficient algebra the full sort-labelled native state
function is the original state function on the restricted algebra. -/
theorem totalFunctor_points (b : R →+* S)
    (K : Type u) [CommRing K] [Algebra S K]
    {X Y : TotalCategory (polynomialTotalSemantics R)} (a : X ⟶ Y) :
    letI : Algebra R K := Algebra.compHom K b
    PolynomialIndexedPoints.map (R := S) K ((totalFunctor b).map a) =
      PolynomialIndexedPoints.map (R := R) K a := by
  letI : Algebra R K := Algebra.compHom K b
  rcases X with ⟨T, A⟩
  rcases Y with ⟨U, B⟩
  rcases a with ⟨⟨f⟩, a⟩
  revert a
  refine Quotient.inductionOn f ?_
  intro i a
  funext ⟨s, x⟩
  simp only [PolynomialIndexedPoints.map, totalFunctor_base]
  rw [totalFunctor_state]
  change (⟨i.onSort s,
    (((NaturalModels.coefficientChange T.obj b).map a ≫
      (polynomialCoefficientFamily.interchange (CommRingCat.ofHom b)
        (ObjectProperty.homMk (Theory.ofInterpretation i) : T ⟶ U)).hom.app B).val.app K s x)⟩ :
      PolynomialIndexedPoints.Points K ((totalFunctor b).obj ⟨U, B⟩)) =
    ⟨i.onSort s, a.val.app K s x⟩
  rw [polynomialCoefficientFamily_interchange (CommRingCat.ofHom b) i]
  simp only [eqToIso.hom, eqToHom_app, NaturalModels.comp_apply]
  rfl

variable {k : Type u} [CommRing k] [Algebra k R] [Algebra k S]
  (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : P.shape = Q)

/-- The existing coefficient action evaluates the identical original model
as the strong total coefficient functor, at every original vertex. -/
theorem original_vertex (b : R →ₐ[k] S) (D : SemanticDiagram P R) (v : Q.Vertex) :
    totalAtShape P Q same ((semanticDiagramCoefficientFunctor (P := P) b).obj D) v =
      (totalFunctor b.toRingHom).obj (totalAtShape P Q same D v) := by
  cases same
  apply congrArg (fun A : NaturalModels S (P.theory v) =>
    (⟨diagramPolynomialTheory P v, A⟩ : TotalCategory (polynomialTotalSemantics S)))
  exact Sigma.ext rfl (heq_of_eq (semanticDiagramCoefficientFunctor_models b D v))

/-- The original coefficient vertex equality is over the identity theory,
so it introduces no new translation of a primitive name. -/
theorem original_vertex_base (b : R →ₐ[k] S) (D : SemanticDiagram P R) (v : Q.Vertex) :
    (eqToHom (original_vertex P Q same b D v)).base = 𝟙 _ := by
  have base_transport {X Y : TotalCategory (polynomialTotalSemantics S)} (h : X = Y) :
      (eqToHom h).base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) := by
    cases h
    rfl
  rw [base_transport]
  have hbase : congrArg Pseudofunctor.CoGrothendieck.base
      (original_vertex P Q same b D v) = rfl := Subsingleton.elim _ _
  rw [hbase]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialIndexedNativeComparisons

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Equality of models at the same rank fixes every original labelled
state vector. This auxiliary lemma exposes equality transport only. -/
theorem sameRank_point (T : PolynomialTheory.{u})
    {rank : T.obj.signature.SortType → ℕ} {A B : NaturalModel S T.obj rank}
    (h : A = B) (K : Type u) [CommRing K] [Algebra S K]
    (s : T.obj.signature.SortType) (x : Fin (rank s) → K) :
    PolynomialIndexedPoints.map K
      (eqToHom (congrArg (fun M : NaturalModel S T.obj rank =>
        (⟨T, ⟨rank, M⟩⟩ : TotalCategory (polynomialTotalSemantics S))) h))
      (⟨s, x⟩ : PolynomialIndexedPoints.Points K
        (⟨T, ⟨rank, A⟩⟩ : TotalCategory (polynomialTotalSemantics S))) =
      (⟨s, x⟩ : PolynomialIndexedPoints.Points K
        (⟨T, ⟨rank, B⟩⟩ : TotalCategory (polynomialTotalSemantics S))) := by
  cases h
  exact congrFun (PolynomialIndexedPoints.map_id (R := S) K
    (⟨T, ⟨rank, A⟩⟩ : TotalCategory (polynomialTotalSemantics S)))
      (⟨s, x⟩ : PolynomialIndexedPoints.Points K
        (⟨T, ⟨rank, A⟩⟩ : TotalCategory (polynomialTotalSemantics S)))

variable {k : Type u} [CommRing k] [Algebra k R] [Algebra k S]
  (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : P.shape = Q)

/-- An arbitrary original full state, with the exact prescribed rank cast.
This is the same state-vector construction used by the original name pins. -/
def originalPoint (K : Type u) (D : SemanticDiagram P R) (v : Q.Vertex)
    (s : (theoryAtShape P Q same v).obj.signature.SortType)
    (x : Fin (rankAtShape P Q same v s) → K) :
    PolynomialIndexedPoints.Points K (totalAtShape P Q same D v) :=
  ⟨s, cast (congrArg (fun n => Fin n → K)
    (congrFun (modelAtShape_rank P Q same D v) s).symm) x⟩

/-- The original vertex equality fixes arbitrary original states, including
empty and zero-rank vectors. -/
theorem original_vertex_point (b : R →ₐ[k] S) (D : SemanticDiagram P R)
    (K : Type u) [CommRing K] [Algebra S K] (v : Q.Vertex)
    (s : (theoryAtShape P Q same v).obj.signature.SortType)
    (x : Fin (rankAtShape P Q same v s) → K) :
    PolynomialIndexedPoints.map K
      (eqToHom (original_vertex P Q same b D v) :
        totalAtShape P Q same ((semanticDiagramCoefficientFunctor (P := P) b).obj D) v ⟶
          (totalFunctor b.toRingHom).obj (totalAtShape P Q same D v))
      (originalPoint P Q same K ((semanticDiagramCoefficientFunctor (P := P) b).obj D) v s x) =
    (originalPoint P Q same K D v s x : PolynomialIndexedPoints.Points K
        ((totalFunctor b.toRingHom).obj (totalAtShape P Q same D v))) := by
  cases same
  exact sameRank_point (diagramPolynomialTheory P v)
    (semanticDiagramCoefficientFunctor_models b D v) K s x

/-- The inverse original model equality also lies over the identity theory. -/
theorem original_vertex_inv_base (b : R →ₐ[k] S) (D : SemanticDiagram P R) (v : Q.Vertex) :
    (eqToHom (original_vertex P Q same b D v).symm).base = 𝟙 _ := by
  have base_transport {X Y : TotalCategory (polynomialTotalSemantics S)} (h : X = Y) :
      (eqToHom h).base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) := by
    cases h
    rfl
  rw [base_transport]
  have hbase : congrArg Pseudofunctor.CoGrothendieck.base
      (original_vertex P Q same b D v).symm = rfl := Subsingleton.elim _ _
  rw [hbase]
  rfl

/-- The complete all-algebra labelled state readouts, together with the
original theory arrow, determine an actual native total arrow. -/
theorem total_hom_ext {X Y : TotalCategory (polynomialTotalSemantics S)}
    {f g : X ⟶ Y} (hb : f.base = g.base)
    (hp : ∀ (K : Type u) [CommRing K] [Algebra S K],
      PolynomialIndexedPoints.map K f = PolynomialIndexedPoints.map K g) : f = g := by
  rcases f with ⟨f, a⟩
  rcases g with ⟨g, c⟩
  change f = g at hb
  cases hb
  have hc : a = c := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    have h := congrFun (hp K) (⟨s, x⟩ : PolynomialIndexedPoints.Points K X)
    simp only [PolynomialIndexedPoints.map] at h
    exact (cast_inj _).mp (eq_of_heq (Sigma.mk.inj h).2)
  cases hc
  rfl

/-- Each original generator is the same original scalar-restricted native
arrow, after the two explicit original model equalities. -/
theorem original_edge (b : R →ₐ[k] S) (D : SemanticDiagram P R) (e : Q.Edge) :
    eqToHom (original_vertex P Q same b D e.1) ≫
      (totalFunctor b.toRingHom).map (edgeAtShape P Q same D e) =
    edgeAtShape P Q same ((semanticDiagramCoefficientFunctor (P := P) b).obj D) e ≫
      eqToHom (original_vertex P Q same b D e.2.1) := by
  cases same
  apply total_hom_ext
  · simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      original_vertex_base, totalFunctor_base, edgeAtShape_base, Category.id_comp, Category.comp_id]
  intro K inst alg
  letI : Algebra R K := Algebra.compHom K b.toRingHom
  funext ⟨s, x⟩
  rw [PolynomialIndexedPoints.map_comp, PolynomialIndexedPoints.map_comp]
  change PolynomialIndexedPoints.map K
      ((totalFunctor b.toRingHom).map (edgeAtShape P P.shape rfl D e))
      (PolynomialIndexedPoints.map K (eqToHom (original_vertex P P.shape rfl b D e.1)) ⟨s, x⟩) =
    PolynomialIndexedPoints.map K (eqToHom (original_vertex P P.shape rfl b D e.2.1))
      (PolynomialIndexedPoints.map K
        (edgeAtShape P P.shape rfl ((semanticDiagramCoefficientFunctor (P := P) b).obj D) e) ⟨s, x⟩)
  have hs := original_vertex_point P P.shape rfl b D K e.1 s x
  change PolynomialIndexedPoints.map K (eqToHom (original_vertex P P.shape rfl b D e.1))
    (⟨s, x⟩ : PolynomialIndexedPoints.Points K
      (totalAtShape P P.shape rfl ((semanticDiagramCoefficientFunctor (P := P) b).obj D) e.1)) =
    ⟨s, x⟩ at hs
  rw [hs, totalFunctor_points]
  change (⟨(P.interpretation e).onSort s, (D.edge e).val.app K s x⟩ :
      PolynomialIndexedPoints.Points K ((totalFunctor b.toRingHom).obj
        (totalAtShape P P.shape rfl D e.2.1))) =
    PolynomialIndexedPoints.map K (eqToHom (original_vertex P P.shape rfl b D e.2.1))
      ⟨(P.interpretation e).onSort s,
        (((semanticDiagramCoefficientFunctor (P := P) b).obj D).edge e).val.app K s x⟩
  rw [semanticDiagramCoefficientFunctor_edges]
  exact (original_vertex_point P P.shape rfl b D K e.2.1
    ((P.interpretation e).onSort s) ((D.edge e).val.app K s x)).symm

variable {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- The literal existing coefficient fiber is kept opaque while checking
indexed native compositions. This is an implementation barrier for its large
coefficient record, with an exact readout immediately below; no new model
or comparison data is supplied. -/
@[irreducible] def fiberObject (b : R →ₐ[k] S) (D : IndexedSemanticDiagram P (R := R)) :
    SemanticDiagram (P D.1) S :=
  (semanticDiagramCoefficientFunctor (P := P D.1) b).obj D.2

omit [Groupoid I] in
/-- The opaque implementation barrier is exactly the existing all-algebra
coefficient action on the original semantic diagram. -/
theorem fiberObject_eq (b : R →ₐ[k] S) (D : IndexedSemanticDiagram P (R := R)) :
    fiberObject P b D = (semanticDiagramCoefficientFunctor (P := P D.1) b).obj D.2 := by
  unfold fiberObject
  rfl

/-- Native coefficient transport retains the original index and the entire
independent diagram at that index. -/
def object (b : R →ₐ[k] S) (D : IndexedSemanticDiagram P (R := R)) :
    IndexedSemanticDiagram P (R := S) :=
  ⟨D.1, fiberObject P b D⟩

omit [Groupoid I] in
/-- Each literal indexed coefficient vertex is the original strong total
functor's model, with the coefficient-record implementation kept opaque. -/
theorem vertexEquality (b : R →ₐ[k] S) (D : IndexedSemanticDiagram P (R := R))
    (v : Q.Vertex) :
    totalAtShape (P D.1) Q (same D.1) (object P b D).2 v =
      (totalFunctor b.toRingHom).obj (totalAtShape (P D.1) Q (same D.1) D.2 v) := by
  change totalAtShape (P D.1) Q (same D.1) (fiberObject P b D) v = _
  rw [fiberObject_eq]
  exact original_vertex (P D.1) Q (same D.1) b D.2 v

omit [Groupoid I] in
/-- The literal indexed vertex equality is over the unchanged original theory. -/
theorem vertexEquality_base (b : R →ₐ[k] S) (D : IndexedSemanticDiagram P (R := R))
    (v : Q.Vertex) : (eqToHom (vertexEquality P Q same b D v)).base = 𝟙 _ := by
  have base_transport {X Y : TotalCategory (polynomialTotalSemantics S)} (h : X = Y) :
      (eqToHom h).base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) := by
    cases h
    rfl
  rw [base_transport]
  have hbase : congrArg Pseudofunctor.CoGrothendieck.base
      (vertexEquality P Q same b D v) = rfl := Subsingleton.elim _ _
  rw [hbase]
  rfl

omit [Groupoid I] in
/-- The inverse indexed vertex equality has the same original identity base. -/
theorem vertexEquality_inv_base (b : R →ₐ[k] S) (D : IndexedSemanticDiagram P (R := R))
    (v : Q.Vertex) : (eqToHom (vertexEquality P Q same b D v).symm).base = 𝟙 _ := by
  have base_transport {X Y : TotalCategory (polynomialTotalSemantics S)} (h : X = Y) :
      (eqToHom h).base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) := by
    cases h
    rfl
  rw [base_transport]
  have hbase : congrArg Pseudofunctor.CoGrothendieck.base
      (vertexEquality P Q same b D v).symm = rfl := Subsingleton.elim _ _
  rw [hbase]
  rfl

omit [Groupoid I] in
/-- The original generator readout is transported through only the exact
coefficient-record implementation equality. -/
theorem edgeEquality (b : R →ₐ[k] S) (D : IndexedSemanticDiagram P (R := R))
    (e : Q.Edge) :
    eqToHom (vertexEquality P Q same b D e.1) ≫
      (totalFunctor b.toRingHom).map (edgeAtShape (P D.1) Q (same D.1) D.2 e) =
    edgeAtShape (P D.1) Q (same D.1) (object P b D).2 e ≫
      eqToHom (vertexEquality P Q same b D e.2.1) := by
  unfold object fiberObject
  exact original_edge (P D.1) Q (same D.1) b D.2 e

/-- Original full vertex isomorphisms are transported by the original strong
coefficient transformation, at the literal original coefficient objects. -/
@[irreducible] def vertexIso (b : R →ₐ[k] S) {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison (T.theory.toTheoryIndex) (T.nativeData (R := R)) D E) (v : Q.Vertex) :
    totalAtShape (P D.1) Q (same D.1) (object P b D).2 v ≅
      totalAtShape (P E.1) Q (same E.1) (object P b E).2 v :=
  eqToIso (vertexEquality P Q same b D v) ≪≫
    (totalFunctor b.toRingHom).mapIso (a.vertexIso v) ≪≫
      (eqToIso (vertexEquality P Q same b E v)).symm

/-- The actual forward vertex map uses the original strong coefficient
map and the two original model equalities. The explicit API prevents repeated
unfolding of a whole native comparison during composition checking. -/
theorem vertexIso_hom (b : R →ₐ[k] S) {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison (T.theory.toTheoryIndex) (T.nativeData (R := R)) D E) (v : Q.Vertex) :
    (vertexIso P Q same T b a v).hom =
      eqToHom (vertexEquality P Q same b D v) ≫
        (totalFunctor b.toRingHom).map (a.vertexIso v).hom ≫
          eqToHom (vertexEquality P Q same b E v).symm := by
  unfold vertexIso
  rfl

/-- The coefficient action retains exactly φ, rather than replacing it with
an identity or a separately completed semantic comparison. -/
theorem vertexIso_base (b : R →ₐ[k] S) {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison (T.theory.toTheoryIndex) (T.nativeData (R := R)) D E) (v : Q.Vertex) :
    (vertexIso P Q same T b a v).hom.base = T.theory.map a.index v := by
  simp only [vertexIso, Iso.trans_hom, eqToIso.hom, Iso.symm_hom, eqToIso.inv,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, vertexEquality_base,
    vertexEquality_inv_base, Functor.mapIso_hom, totalFunctor_base,
    Category.id_comp]
  exact (Category.comp_id _).trans (a.vertex_base v)

/-- Ordinary category conjugation transports a raw generator square.
Keeping the four Isos abstract avoids expanding native polynomial models. -/
private theorem conjugate_square {C : Type*} [Category C]
    {A B X Y A' B' X' Y' : C}
    (d₀ : A' ≅ A) (d₁ : B' ≅ B) (e₀ : X' ≅ X) (e₁ : Y' ≅ Y)
    (a : A ⟶ X) (c : B ⟶ Y) (h : A ⟶ B) (j : X ⟶ Y)
    (h' : A' ⟶ B') (j' : X' ⟶ Y')
    (ds : d₀.hom ≫ h = h' ≫ d₁.hom)
    (es : e₀.hom ≫ j = j' ≫ e₁.hom)
    (sq : a ≫ j = h ≫ c) :
    (d₀.hom ≫ a ≫ e₀.inv) ≫ j' = h' ≫ (d₁.hom ≫ c ≫ e₁.inv) := by
  have es' : e₀.inv ≫ j' = j ≫ e₁.inv := by
    apply (cancel_mono e₁.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← es, Iso.inv_hom_id_assoc]
  calc
    (d₀.hom ≫ a ≫ e₀.inv) ≫ j' = d₀.hom ≫ (a ≫ j) ≫ e₁.inv := by
      simp only [Category.assoc, es']
    _ = d₀.hom ≫ (h ≫ c) ≫ e₁.inv := by rw [sq]
    _ = (d₀.hom ≫ h) ≫ c ≫ e₁.inv := by simp only [Category.assoc]
    _ = (h' ≫ d₁.hom) ≫ c ≫ e₁.inv := by rw [ds]
    _ = h' ≫ (d₁.hom ≫ c ≫ e₁.inv) := by simp only [Category.assoc]

/-- The unchanged full native mapped-conjugation equation. This transparent
formula only names the original equality to share its exact elaborated type;
it is never an input certificate or a new preservation hypothesis. -/
private def MappedConjugateFormula {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B X Y : C} {A' B' X' Y' : D}
    (d₀ : A' ≅ F.obj A) (d₁ : B' ≅ F.obj B)
    (e₀ : X' ≅ F.obj X) (e₁ : Y' ≅ F.obj Y)
    (a : A ⟶ X) (c : B ⟶ Y) (h' : A' ⟶ B') (j' : X' ⟶ Y') : Prop :=
  (d₀.hom ≫ F.map a ≫ e₀.inv) ≫ j' =
    h' ≫ (d₁.hom ≫ F.map c ≫ e₁.inv)

/-- Map the original raw square before conjugating its four vertices.
Both categories, the whole functor and every original arrow remain abstract,
so map_comp is checked without expanding an actual polynomial model. -/
private theorem mapped_conjugate_square {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B X Y : C} {A' B' X' Y' : D}
    (d₀ : A' ≅ F.obj A) (d₁ : B' ≅ F.obj B)
    (e₀ : X' ≅ F.obj X) (e₁ : Y' ≅ F.obj Y)
    (a : A ⟶ X) (c : B ⟶ Y) (h : A ⟶ B) (j : X ⟶ Y)
    (h' : A' ⟶ B') (j' : X' ⟶ Y')
    (ds : d₀.hom ≫ F.map h = h' ≫ d₁.hom)
    (es : e₀.hom ≫ F.map j = j' ≫ e₁.hom)
    (sq : a ≫ j = h ≫ c) :
    MappedConjugateFormula F d₀ d₁ e₀ e₁ a c h' j' := by
  exact conjugate_square d₀ d₁ e₀ e₁ (F.map a) (F.map c) (F.map h) (F.map j)
    h' j' ds es (by rw [← F.map_comp, ← F.map_comp, sq])

/-- The original native square is read at the same literal original
vertices before any coefficient map is substituted. -/
private theorem original_square_atShape {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison (T.theory.toTheoryIndex) (T.nativeData (R := R)) D E) (e : Q.Edge) :
    (a.vertexIso e.1).hom ≫ edgeAtShape (P E.1) Q (same E.1) E.2 e =
      edgeAtShape (P D.1) Q (same D.1) D.2 e ≫ (a.vertexIso e.2.1).hom :=
  a.square e

/-- The generic mapped-square theorem is instantiated with the identical
named full equality, retaining every original arrow and original square. -/
private theorem vertexIso_square_formula (b : R →ₐ[k] S)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison (T.theory.toTheoryIndex) (T.nativeData (R := R)) D E) (e : Q.Edge) :
    MappedConjugateFormula
    (C := TotalCategory (polynomialTotalSemantics R))
    (D := TotalCategory (polynomialTotalSemantics S))
    (totalFunctor b.toRingHom)
    (A := totalAtShape (P D.1) Q (same D.1) D.2 e.1)
    (B := totalAtShape (P D.1) Q (same D.1) D.2 e.2.1)
    (X := totalAtShape (P E.1) Q (same E.1) E.2 e.1)
    (Y := totalAtShape (P E.1) Q (same E.1) E.2 e.2.1)
    (A' := totalAtShape (P D.1) Q (same D.1) (object P b D).2 e.1)
    (B' := totalAtShape (P D.1) Q (same D.1) (object P b D).2 e.2.1)
    (X' := totalAtShape (P E.1) Q (same E.1) (object P b E).2 e.1)
    (Y' := totalAtShape (P E.1) Q (same E.1) (object P b E).2 e.2.1)
    (eqToIso (vertexEquality P Q same b D e.1))
    (eqToIso (vertexEquality P Q same b D e.2.1))
    (eqToIso (vertexEquality P Q same b E e.1))
    (eqToIso (vertexEquality P Q same b E e.2.1))
    (a.vertexIso e.1).hom (a.vertexIso e.2.1).hom
    (edgeAtShape (P D.1) Q (same D.1) (object P b D).2 e)
    (edgeAtShape (P E.1) Q (same E.1) (object P b E).2 e) := by
  exact mapped_conjugate_square
    (C := TotalCategory (polynomialTotalSemantics R))
    (D := TotalCategory (polynomialTotalSemantics S))
    (totalFunctor b.toRingHom)
    (A := totalAtShape (P D.1) Q (same D.1) D.2 e.1)
    (B := totalAtShape (P D.1) Q (same D.1) D.2 e.2.1)
    (X := totalAtShape (P E.1) Q (same E.1) E.2 e.1)
    (Y := totalAtShape (P E.1) Q (same E.1) E.2 e.2.1)
    (A' := totalAtShape (P D.1) Q (same D.1) (object P b D).2 e.1)
    (B' := totalAtShape (P D.1) Q (same D.1) (object P b D).2 e.2.1)
    (X' := totalAtShape (P E.1) Q (same E.1) (object P b E).2 e.1)
    (Y' := totalAtShape (P E.1) Q (same E.1) (object P b E).2 e.2.1)
    (eqToIso (vertexEquality P Q same b D e.1))
    (eqToIso (vertexEquality P Q same b D e.2.1))
    (eqToIso (vertexEquality P Q same b E e.1))
    (eqToIso (vertexEquality P Q same b E e.2.1))
    (a.vertexIso e.1).hom (a.vertexIso e.2.1).hom
    (edgeAtShape (P D.1) Q (same D.1) D.2 e)
    (edgeAtShape (P E.1) Q (same E.1) E.2 e)
    (edgeAtShape (P D.1) Q (same D.1) (object P b D).2 e)
    (edgeAtShape (P E.1) Q (same E.1) (object P b E).2 e)
    (edgeEquality P Q same b D e) (edgeEquality P Q same b E e) (original_square_atShape P Q same T a e)


/-- All original E22 generator squares survive coefficient change because
they are mapped by that same strong total functor. -/
theorem vertexIso_square (b : R →ₐ[k] S) {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison (T.theory.toTheoryIndex) (T.nativeData (R := R)) D E) (e : Q.Edge) :
    (vertexIso P Q same T b a e.1).hom ≫
      edgeAtShape (P E.1) Q (same E.1) (object P b E).2 e =
    edgeAtShape (P D.1) Q (same D.1) (object P b D).2 e ≫
      (vertexIso P Q same T b a e.2.1).hom := by
  rw [vertexIso_hom, vertexIso_hom]
  simpa only [MappedConjugateFormula, eqToIso.hom, eqToIso.inv] using
    vertexIso_square_formula P Q same T b a e

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialIndexedNativeComparisons

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)

/-- Equality transport of arbitrary original full-vector name markings
commutes with scalar restriction, without a completed pin-action input. -/
theorem name_point (Name : I → Q.Vertex → Type u)
    (position : (i : I) → (v : Q.Vertex) → Name i v →
      (theoryAtShape (P i) Q (same i) v).obj.signature.SortType)
    (A : OriginalNameIndex P Q same T.theory Name position)
    (b : R →ₐ[k] S) (D : IndexedSemanticDiagram P (R := R))
    (K : Type u) [CommRing K] [Algebra S K] (v : Q.Vertex)
    (p : ((A.toRankedLabels T.rank_map v).vectors K).obj D.1) :
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    PolynomialIndexedPoints.map K
      (eqToHom (vertexEquality P Q same b D v))
      ((A.toStatePins T.rank_map (R := S)).point D.1 (object P b D).2 K v p) =
        (A.toStatePins T.rank_map (R := R)).point D.1 D.2 K v p := by
  letI : Algebra R K := Algebra.compHom K b.toRingHom
  unfold object fiberObject
  exact original_vertex_point (P D.1) Q (same D.1) b D.2 K v (position D.1 v p.1) p.2

omit [Groupoid I] in
/-- Original parameter values use the original coefficient-algebra action;
their labels and actual sort names stay unchanged. -/
theorem parameter_point (b : R →ₐ[k] S) (D : IndexedSemanticDiagram P (R := R))
    (K : Type u) [CommRing K] [Algebra S K] (v : Q.Vertex)
    (p : ParameterNames (P D.1) Q (same D.1) v) :
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    PolynomialIndexedPoints.map K
      (eqToHom (vertexEquality P Q same b D v))
      (parameterNamePoint (P := P) (Q := Q) (same := same) D.1 (object P b D).2 K v p) =
        parameterNamePoint (P := P) (Q := Q) (same := same) D.1 D.2 K v p := by
  letI : Algebra R K := Algebra.compHom K b.toRingHom
  unfold object fiberObject
  have shapeEq := same D.1
  cases shapeEq
  rcases p with ⟨p, atVertex⟩
  subst v
  exact original_vertex_point (P D.1) (P D.1).shape rfl b D.2 K _ _
    (fun j => algebraMap S K (b (D.2.parameters p j)))

/-- Ordinary functorial point actions respect conjugation of a native
arrow. All category and point objects remain abstract in this proof. -/
private theorem conjugate_point {C : Type*} [Category C] (L : C ⥤ Type u)
    {X Y X' Y' : C} (d : X' ≅ X) (e : Y' ≅ Y) (a : X ⟶ Y)
    (p : L.obj X') (q : L.obj Y')
    (h : L.map a (L.map d.hom p) = L.map e.hom q) :
    L.map (d.hom ≫ a ≫ e.inv) p = q := by
  apply (L.mapIso e).toEquiv.injective
  rw [FunctorToTypes.map_comp_apply, FunctorToTypes.map_comp_apply]
  exact (FunctorToTypes.map_hom_map_inv_apply L e _).trans h

/-- The same transported native vertex acts on every original marked
vector. This API lemma reduces conjugation to the original state equation. -/
theorem vertexIso_point (b : R →ₐ[k] S)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison (T.theory.toTheoryIndex) (T.nativeData (R := R)) D E)
    (K : Type u) [CommRing K] [Algebra S K] (v : Q.Vertex)
    (p : PolynomialIndexedPoints.Points K
      (totalAtShape (P D.1) Q (same D.1) (object P b D).2 v))
    (q : PolynomialIndexedPoints.Points K
      (totalAtShape (P E.1) Q (same E.1) (object P b E).2 v))
    (h : letI : Algebra R K := Algebra.compHom K b.toRingHom
      PolynomialIndexedPoints.map (R := R) K (a.vertexIso v).hom
        (PolynomialIndexedPoints.map (R := S) K
          (eqToHom (vertexEquality P Q same b D v) :
            totalAtShape (P D.1) Q (same D.1) (object P b D).2 v ⟶
              (totalFunctor b.toRingHom).obj (totalAtShape (P D.1) Q (same D.1) D.2 v)) p) =
        PolynomialIndexedPoints.map (R := S) K
          (eqToHom (vertexEquality P Q same b E v) :
            totalAtShape (P E.1) Q (same E.1) (object P b E).2 v ⟶
              (totalFunctor b.toRingHom).obj (totalAtShape (P E.1) Q (same E.1) E.2 v)) q) :
    PolynomialIndexedPoints.map (R := S) K (vertexIso P Q same T b a v).hom p = q := by
  letI : Algebra R K := Algebra.compHom K b.toRingHom
  let d := eqToIso (vertexEquality P Q same b D v)
  let e := eqToIso (vertexEquality P Q same b E v)
  let L := PolynomialIndexedPoints.functor (R := S) K
  have hc : L.map ((totalFunctor b.toRingHom).map (a.vertexIso v).hom)
      (L.map d.hom p) = L.map e.hom q := by
    change PolynomialIndexedPoints.map (R := S) K
      ((totalFunctor b.toRingHom).map (a.vertexIso v).hom)
      (PolynomialIndexedPoints.map (R := S) K d.hom p) =
        PolynomialIndexedPoints.map (R := S) K e.hom q
    rw [totalFunctor_points]
    exact h
  rw [vertexIso_hom]
  exact @conjugate_point (TotalCategory (polynomialTotalSemantics S)) inferInstance L
    ((totalFunctor b.toRingHom).obj (totalAtShape (P D.1) Q (same D.1) D.2 v))
    ((totalFunctor b.toRingHom).obj (totalAtShape (P E.1) Q (same E.1) E.2 v))
    (totalAtShape (P D.1) Q (same D.1) (object P b D).2 v)
    (totalAtShape (P E.1) Q (same E.1) (object P b E).2 v)
    d e ((totalFunctor b.toRingHom).map (a.vertexIso v).hom) p q hc

/-- Every actual cross-index native Hom changes coefficients while retaining
φ, every native full isomorphism, each E22 square and all four original pins. -/
def comparison (b : R →ₐ[k] S) {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison (T.theory.toTheoryIndex) (T.nativeData (R := R)) D E) :
    Comparison (T.theory.toTheoryIndex) (T.nativeData (R := S))
      (object P b D) (object P b E) where
  index := a.index
  vertexIso := vertexIso P Q same T b a
  vertex_base := vertexIso_base P Q same T b a
  square := vertexIso_square P Q same T b a
  shared_source K _ _ v p := by
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    have hp : PolynomialIndexedPoints.map (R := S) K
        (eqToHom (vertexEquality P Q same b D v))
        ((T.nativeData (R := S)).sharedSource.point (object P b D).1 (object P b D).2 K v p) =
      (T.nativeData (R := R)).sharedSource.point D.1 D.2 K v p :=
      name_point P Q same T _ _ T.sharedSource b D K v p
    have hq : PolynomialIndexedPoints.map (R := S) K
        (eqToHom (vertexEquality P Q same b E v))
        ((T.nativeData (R := S)).sharedSource.point (object P b E).1 (object P b E).2 K v (((T.nativeData (R := S)).sharedSource.labels K v).map a.index p)) =
      (T.nativeData (R := R)).sharedSource.point E.1 E.2 K v (((T.nativeData (R := S)).sharedSource.labels K v).map a.index p) :=
      name_point P Q same T _ _ T.sharedSource b E K v (((T.nativeData (R := S)).sharedSource.labels K v).map a.index p)
    apply vertexIso_point P Q same T b a K v
    rw [hp, hq]
    exact a.shared_source K v p
  shared_target K _ _ v p := by
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    have hp : PolynomialIndexedPoints.map (R := S) K
        (eqToHom (vertexEquality P Q same b D v))
        ((T.nativeData (R := S)).sharedTarget.point (object P b D).1 (object P b D).2 K v p) =
      (T.nativeData (R := R)).sharedTarget.point D.1 D.2 K v p :=
      name_point P Q same T _ _ T.sharedTarget b D K v p
    have hq : PolynomialIndexedPoints.map (R := S) K
        (eqToHom (vertexEquality P Q same b E v))
        ((T.nativeData (R := S)).sharedTarget.point (object P b E).1 (object P b E).2 K v (((T.nativeData (R := S)).sharedTarget.labels K v).map a.index p)) =
      (T.nativeData (R := R)).sharedTarget.point E.1 E.2 K v (((T.nativeData (R := S)).sharedTarget.labels K v).map a.index p) :=
      name_point P Q same T _ _ T.sharedTarget b E K v (((T.nativeData (R := S)).sharedTarget.labels K v).map a.index p)
    apply vertexIso_point P Q same T b a K v
    rw [hp, hq]
    exact a.shared_target K v p
  fixed K _ _ v p := by
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    have hp : PolynomialIndexedPoints.map (R := S) K
        (eqToHom (vertexEquality P Q same b D v))
        ((T.nativeData (R := S)).fixed.point (object P b D).1 (object P b D).2 K v p) =
      (T.nativeData (R := R)).fixed.point D.1 D.2 K v p :=
      name_point P Q same T _ _ T.fixed b D K v p
    have hq : PolynomialIndexedPoints.map (R := S) K
        (eqToHom (vertexEquality P Q same b E v))
        ((T.nativeData (R := S)).fixed.point (object P b E).1 (object P b E).2 K v (((T.nativeData (R := S)).fixed.labels K v).map a.index p)) =
      (T.nativeData (R := R)).fixed.point E.1 E.2 K v (((T.nativeData (R := S)).fixed.labels K v).map a.index p) :=
      name_point P Q same T _ _ T.fixed b E K v (((T.nativeData (R := S)).fixed.labels K v).map a.index p)
    apply vertexIso_point P Q same T b a K v
    rw [hp, hq]
    exact a.fixed K v p
  parameter K _ _ v p := by
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    have hp : PolynomialIndexedPoints.map (R := S) K
        (eqToHom (vertexEquality P Q same b D v))
        ((T.nativeData (R := S)).parameter.point (object P b D).1 (object P b D).2 K v p) =
      (T.nativeData (R := R)).parameter.point D.1 D.2 K v p :=
      parameter_point P Q same b D K v p
    have hq : PolynomialIndexedPoints.map (R := S) K
        (eqToHom (vertexEquality P Q same b E v))
        ((T.nativeData (R := S)).parameter.point (object P b E).1 (object P b E).2 K v (((T.nativeData (R := S)).parameter.labels K v).map a.index p)) =
      (T.nativeData (R := R)).parameter.point E.1 E.2 K v (((T.nativeData (R := S)).parameter.labels K v).map a.index p) :=
      parameter_point P Q same b E K v (((T.nativeData (R := S)).parameter.labels K v).map a.index p)
    apply vertexIso_point P Q same T b a K v
    rw [hp, hq]
    exact a.parameter K v p

/-- The original index is retained on every native coefficient Hom. -/
theorem comparison_index (b : R →ₐ[k] S) {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison (T.theory.toTheoryIndex) (T.nativeData (R := R)) D E) :
    @Comparison.index S ‹CommRing S› I ‹Groupoid I› Q (T.theory.toTheoryIndex)
        (fun i => SemanticDiagram (P i) S) (T.nativeData (R := S))
        (object P b D) (object P b E) (comparison P Q same T b a) =
      @Comparison.index R ‹CommRing R› I ‹Groupoid I› Q (T.theory.toTheoryIndex)
        (fun i => SemanticDiagram (P i) R) (T.nativeData (R := R)) D E a := by
  exact (show @Eq (D.1 ⟶ E.1)
    (@Comparison.index S ‹CommRing S› I ‹Groupoid I› Q (T.theory.toTheoryIndex)
      (fun i => SemanticDiagram (P i) S) (T.nativeData (R := S))
      (object P b D) (object P b E) (comparison P Q same T b a))
    (@Comparison.index R ‹CommRing R› I ‹Groupoid I› Q (T.theory.toTheoryIndex)
      (fun i => SemanticDiagram (P i) R) (T.nativeData (R := R)) D E a) from rfl)

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams PolynomialIndexedNativeComparisons

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)

universe c₁ c₂ h₁ h₂

/-- Ordinary functor conjugation sends the original identity to identity. -/
private theorem indexedConjugateId {C : Type c₁} {D : Type c₂}
    [Category.{h₁} C] [Category.{h₂} D] (F : C ⥤ D)
    {X : C} {X' : D} (e : X' ≅ F.obj X) :
    e.hom ≫ F.map (𝟙 X) ≫ e.inv = 𝟙 X' := by
  rw [F.map_id, Category.id_comp, e.hom_inv_id]

/-- Ordinary functor conjugation preserves composition with its actual
middle equality Iso retained. -/
private theorem indexedConjugateComp {C : Type c₁} {D : Type c₂}
    [Category.{h₁} C] [Category.{h₂} D] (F : C ⥤ D)
    {X Y Z : C} {X' Y' Z' : D}
    (d : X' ≅ F.obj X) (e : Y' ≅ F.obj Y) (f : Z' ≅ F.obj Z)
    (a : X ⟶ Y) (b : Y ⟶ Z) :
    d.hom ≫ F.map (a ≫ b) ≫ f.inv =
      (d.hom ≫ F.map a ≫ e.inv) ≫ (e.hom ≫ F.map b ≫ f.inv) := by
  rw [F.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The actual native coefficient map preserves the original identity.
This lemma checks that obligation separately from composition. -/
private theorem indexedCoefficientComparisonRefl (b : R →ₐ[k] S)
    (D : IndexedSemanticDiagram P (R := R)) :
    PolynomialIndexedCoefficients.comparison P Q same T b (Comparison.refl D) =
      Comparison.refl (PolynomialIndexedCoefficients.object P b D) := by
  refine Comparison.ext ?_ ?_
  · rfl
  funext v
  apply Iso.ext
  change (PolynomialIndexedCoefficients.vertexIso P Q same T b (Comparison.refl D) v).hom = 𝟙 _
  rw [PolynomialIndexedCoefficients.vertexIso_hom]
  exact indexedConjugateId (PolynomialIndexedCoefficients.totalFunctor b.toRingHom)
    (eqToIso (PolynomialIndexedCoefficients.vertexEquality P Q same b D v))

/-- The actual native coefficient map preserves the original comparison
product, with its original intermediate vertex and equality Iso retained. -/
private theorem indexedCoefficientComparisonTrans (b : R →ₐ[k] S)
    {D E F : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E)
    (c : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) E F) :
    PolynomialIndexedCoefficients.comparison P Q same T b (a.trans c) =
      (PolynomialIndexedCoefficients.comparison P Q same T b a).trans
        (PolynomialIndexedCoefficients.comparison P Q same T b c) := by
  refine Comparison.ext ?_ ?_
  · rfl
  funext v
  apply Iso.ext
  change (PolynomialIndexedCoefficients.vertexIso P Q same T b (a.trans c) v).hom =
    (PolynomialIndexedCoefficients.vertexIso P Q same T b a v).hom ≫
      (PolynomialIndexedCoefficients.vertexIso P Q same T b c v).hom
  rw [PolynomialIndexedCoefficients.vertexIso_hom, PolynomialIndexedCoefficients.vertexIso_hom,
    PolynomialIndexedCoefficients.vertexIso_hom]
  exact indexedConjugateComp (PolynomialIndexedCoefficients.totalFunctor b.toRingHom)
    (eqToIso (PolynomialIndexedCoefficients.vertexEquality P Q same b D v))
    (eqToIso (PolynomialIndexedCoefficients.vertexEquality P Q same b E v))
    (eqToIso (PolynomialIndexedCoefficients.vertexEquality P Q same b F v))
    (a.vertexIso v).hom (c.vertexIso v).hom

/-- Arbitrary coefficient change acts on the same constructed indexed
native groupoid, preserving its original φ and all four original point families. -/
def indexedSemanticCoefficientFunctor (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    IndexedSemanticDiagram P (R := R) ⥤ IndexedSemanticDiagram P (R := S) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact {
    obj := PolynomialIndexedCoefficients.object P b
    map := PolynomialIndexedCoefficients.comparison P Q same T b
    map_id D := indexedCoefficientComparisonRefl P Q same T b D
    map_comp a c := indexedCoefficientComparisonTrans P Q same T b a c }

/-- Native coefficient transport retains the original theory-index arrow
on every arbitrary cross-index comparison. -/
theorem indexedSemanticCoefficientFunctor_map_index (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    ∀ {D E : IndexedSemanticDiagram P (R := R)} (a : D ⟶ E),
      ((indexedSemanticCoefficientFunctor P Q same T b).map a).index = a.index := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  intro D E a
  rfl

omit [Groupoid I] in
/-- The native and arithmetic coefficient actions evaluate at the same
literal original coefficient record at each original index. -/
theorem indexedCoefficient_candidate_object (b : R →ₐ[k] S)
    (c : IndexedDiagramCandidate P R) :
    PolynomialIndexedCoefficients.object P b (indexedCandidateObject P c) =
      indexedCandidateObject P (⟨c.1, c.2.mapCoefficients b⟩ : IndexedDiagramCandidate P S) := by
  unfold PolynomialIndexedCoefficients.object PolynomialIndexedCoefficients.fiberObject
  rcases c with ⟨i, c⟩
  change (⟨i, (c.toSemantic.toCandidate.mapCoefficients b).toSemantic⟩ :
    IndexedSemanticDiagram P (R := S)) = ⟨i, (c.mapCoefficients b).toSemantic⟩
  rw [CandidateDiagram.toSemantic_toCandidate]

universe v₁ v₂ v₃ w₁ w₂ w₃

/-- Private ordinary full-faithful lifting helper. Its application below
uses the already derived native/GL Hom equivalence, with no new assumption. -/
private def indexedCoefficientLift
    {A : Type v₁} {B : Type v₂} {C : Type v₃}
    [Category.{w₁} A] [Category.{w₂} B] [Category.{w₃} C]
    (F : A ⥤ C) (E : B ⥤ C) (hE : E.FullyFaithful)
    (obj : A → B) (h : ∀ a, F.obj a = E.obj (obj a)) : A ⥤ B where
  obj := obj
  map {a b} f := hE.preimage (eqToHom (h a).symm ≫ F.map f ≫ eqToHom (h b))
  map_id a := by
    apply hE.map_injective
    rw [Functor.FullyFaithful.map_preimage, F.map_id, E.map_id]
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp {a b c} f g := by
    apply hE.map_injective
    simp only [Functor.FullyFaithful.map_preimage, Functor.map_comp,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The abstract full-faithful lift commutes with its original evaluation.
Only ordinary category equations are checked before concrete substitution. -/
private def indexedCoefficientLiftIso
    {A : Type v₁} {B : Type v₂} {C : Type v₃}
    [Category.{w₁} A] [Category.{w₂} B] [Category.{w₃} C]
    (F : A ⥤ C) (E : B ⥤ C) (hE : E.FullyFaithful)
    (obj : A → B) (h : ∀ a, F.obj a = E.obj (obj a)) :
    F ≅ indexedCoefficientLift F E hE obj h ⋙ E :=
  NatIso.ofComponents (fun a => eqToIso (h a)) (by
    intro a b f
    change F.map f ≫ eqToHom (h b) =
      eqToHom (h a) ≫ E.map (hE.preimage
        (eqToHom (h a).symm ≫ F.map f ≫ eqToHom (h b)))
    rw [Functor.FullyFaithful.map_preimage]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])

/-- The same original full-GL candidates change coefficients by the native
strong action and their derived full Hom correspondence. Its object action
is the original entrywise coefficient action. -/
def indexedCandidateCoefficientFunctor (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    IndexedDiagramCandidate P R ⥤ IndexedDiagramCandidate P S := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  exact indexedCoefficientLift
    (indexedCandidateEvaluation (R := R) P Q same T ⋙ indexedSemanticCoefficientFunctor P Q same T b)
    (indexedCandidateEvaluation (R := S) P Q same T)
    (indexedCandidateEvaluationFullyFaithful (R := S) P Q same T)
    (fun c => ⟨c.1, c.2.mapCoefficients b⟩)
    (indexedCoefficient_candidate_object P b)

/-- The coefficient functors commute with the same original all-Hom
candidate evaluation, on every original full GL comparison. -/
def indexedCandidateCoefficientEvaluationIso (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    indexedCandidateEvaluation (R := R) P Q same T ⋙ indexedSemanticCoefficientFunctor P Q same T b ≅
      indexedCandidateCoefficientFunctor P Q same T b ⋙ indexedCandidateEvaluation (R := S) P Q same T := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  exact indexedCoefficientLiftIso
    (indexedCandidateEvaluation (R := R) P Q same T ⋙ indexedSemanticCoefficientFunctor P Q same T b)
    (indexedCandidateEvaluation (R := S) P Q same T)
    (indexedCandidateEvaluationFullyFaithful (R := S) P Q same T)
    (fun c => ⟨c.1, c.2.mapCoefficients b⟩)
    (indexedCoefficient_candidate_object P b)

end SHIGURE.ConstrainedChanges


namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)

/-- Transport each original indexed comparison generator using the original
arithmetic rule action and the same full-GL coefficient functor. -/
def indexedDiagramCoefficientGeneratorMap (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    RuleComparisonMap (indexedDiagramCoefficientRuleMap P R b)
      (RuleComparisonGraph.recordArrows (indexedDiagramRules P R))
      (RuleComparisonGraph.recordArrows (indexedDiagramRules P S)) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  exact {
    onGenerator {x y} a :=
      eqToHom ((indexedDiagramCoefficientRuleMap P R b).eval_candidate x) ≫
        (indexedCandidateCoefficientFunctor P Q same T b).map a ≫
          eqToHom ((indexedDiagramCoefficientRuleMap P R b).eval_candidate y).symm }

/-- Equality transports identify the actual recursively evaluated endpoints
of each original generator. This is an ordinary category API lemma. -/
private theorem indexedCoefficientEndpointSquare {C : Type*} [Category C]
    {x y x' y' : C} (p : x' = x) (q : y' = y) (a : x ⟶ y) :
    a ≫ eqToHom q.symm =
      eqToHom p.symm ≫ (eqToHom p ≫ a ≫ eqToHom q.symm) := by
  cases p
  cases q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Generator meaning compatibility is derived from that same coefficient
functor; no word action or all-word naturality is supplied as input. -/
theorem indexedDiagramCoefficientGeneratorMap_sound (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    GeneratorTransportSound (indexedDiagramCoefficientGeneratorMap P Q same T b)
      (indexedCandidateCoefficientFunctor P Q same T b) (fun _ => rfl) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  intro x y a
  exact indexedCoefficientEndpointSquare
    ((indexedDiagramCoefficientRuleMap P R b).eval_candidate x)
    ((indexedDiagramCoefficientRuleMap P R b).eval_candidate y)
    ((indexedCandidateCoefficientFunctor P Q same T b).map a)

/-- Change coefficients in the same tagged arithmetic trees and comparison
words. Identity/product/inverse relations are preserved by the existing
record-comparison transport theorem. -/
def indexedDiagramSyntaxCoefficientFunctor (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    SyntaxGroupoid (indexedDiagramPresentation P R) ⥤
      SyntaxGroupoid (indexedDiagramPresentation P S) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  exact recordComparisonSyntaxTransport (indexedDiagramCoefficientRuleMap P R b)
    (indexedDiagramCoefficientGeneratorMap P Q same T b)
    (indexedCandidateCoefficientFunctor P Q same T b) (fun _ => rfl)
    (indexedDiagramCoefficientGeneratorMap_sound P Q same T b)

/-- The all-word square uses the original tagged arithmetic map, with
actual recursive endpoint evaluations and the same full-GL groupoid. -/
def indexedDiagramCoefficientEvaluationIso (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    indexedDiagramNormalFormFunctor P R ⋙ indexedCandidateCoefficientFunctor P Q same T b ≅
      indexedDiagramSyntaxCoefficientFunctor P Q same T b ⋙ indexedDiagramNormalFormFunctor P S := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  refine NatIso.ofComponents
    (fun x => eqToIso ((indexedDiagramCoefficientRuleMap P R b).eval_candidate x.as.as.candidate).symm) ?_
  rintro ⟨x⟩ ⟨y⟩ a
  refine Quot.inductionOn a ?_
  intro word
  exact freeEvaluation_transport (indexedDiagramCoefficientGeneratorMap P Q same T b)
    (indexedCandidateCoefficientFunctor P Q same T b) (fun _ => rfl)
    (indexedDiagramCoefficientGeneratorMap_sound P Q same T b) word

/-- Arbitrary coefficient change is natural on the same indexed arithmetic
and comparison evaluation equivalence, for every original word and native
Hom, retaining original χ, κ, all original indices and all four pins. -/
def indexedDiagramNativeCoefficientEvaluationIso (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    indexedDiagramEvaluation (R := R) P Q same T ⋙ indexedSemanticCoefficientFunctor P Q same T b ≅
      indexedDiagramSyntaxCoefficientFunctor P Q same T b ⋙ indexedDiagramEvaluation (R := S) P Q same T := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  let N := indexedDiagramNormalFormFunctor P R
  let E := indexedCandidateEvaluation (R := R) P Q same T
  let C := indexedSemanticCoefficientFunctor P Q same T b
  let G := indexedCandidateCoefficientFunctor P Q same T b
  let E' := indexedCandidateEvaluation (R := S) P Q same T
  let W := indexedDiagramSyntaxCoefficientFunctor P Q same T b
  let N' := indexedDiagramNormalFormFunctor P S
  change (N ⋙ E) ⋙ C ≅ W ⋙ (N' ⋙ E')
  exact Functor.associator N E C ≪≫
    Functor.isoWhiskerLeft N (indexedCandidateCoefficientEvaluationIso P Q same T b) ≪≫
      (Functor.associator N G E').symm ≪≫
      Functor.isoWhiskerRight (indexedDiagramCoefficientEvaluationIso P Q same T b) E' ≪≫
      Functor.associator W N' E'

/-- The original all-word naturality equation is a consequence of the
constructed comparison, and applies to every arbitrary comparison word. -/
theorem indexedDiagramNativeCoefficientEvaluationIso_naturality (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := S) P Q same T
    ∀ {x y : SyntaxGroupoid (indexedDiagramPresentation P R)} (a : x ⟶ y),
      (indexedSemanticCoefficientFunctor P Q same T b).map
          ((indexedDiagramEvaluation (R := R) P Q same T).map a) ≫
        (indexedDiagramNativeCoefficientEvaluationIso P Q same T b).hom.app y =
      (indexedDiagramNativeCoefficientEvaluationIso P Q same T b).hom.app x ≫
        (indexedDiagramEvaluation (R := S) P Q same T).map
          ((indexedDiagramSyntaxCoefficientFunctor P Q same T b).map a) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := S) P Q same T
  intro x y a
  exact (indexedDiagramNativeCoefficientEvaluationIso P Q same T b).hom.naturality a

end SHIGURE.ConstrainedChanges
