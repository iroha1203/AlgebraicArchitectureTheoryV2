import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFixedDiagrams
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleCoefficientChange

/-! # Fixed-translation candidate generation and the original rule evaluator

Definitions 8.1 and 8.5 and Theorem 8.6. The same generated presentation
drives the semantic tests, the application domain of the concrete rule
system, its comparison-word evaluation, and its arbitrary coefficient change.
The user-supplied comparison invariance applies only to the additional tests
on records carrying the specified fixed data.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram

open CategoryTheory
open SHIGURE.SemanticChanges
open PolynomialDiagramSchema
open PolynomialRules

variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- Interpret the selected fixed frame on the original natural operations, at its actual carrier. -/
def FrameAt.natural {s : Fin D.carrierCount} (a : FrameAt D s) (A : SemanticData D R) :
    NaturalLinearMap R (D.rank s) (D.rank s) :=
  retypeLinear (congrArg D.rank a.property.symm) (congrArg D.rank a.property.symm) (A.frame a.val)

/-- Basis vectors recover exactly the entries of the named frame. -/
theorem FrameAt.natural_matrix {s : Fin D.carrierCount} (a : FrameAt D s) (A : SemanticData D R) :
    (a.natural A).matrix = a.matrix A.coefficients := by
  obtain ⟨a, rfl⟩ := a
  rfl

/-- The fixed-arrow square on every test algebra, stated directly on the given natural maps. -/
def FixedArrow.NaturalSquare (a : FixedArrow D k) (c : k →+* R) (A : SemanticData D R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : Fin (D.rank (D.source a.edge)) → T),
    (a.target.natural A).run ((A.edge a.edge).run x) =
      (NaturalLinearMap.ofMatrix (a.reference.map c)).run ((a.source.natural A).run x)

/-- Fixed-arrow matrix residuals recover exactly the natural commutative squares.
The reverse implication uses the coefficient ring and all standard basis vectors. -/
theorem FixedArrow.naturalSquare_iff (a : FixedArrow D k) (c : k →+* R) (A : SemanticData D R) :
    a.NaturalSquare c A ↔ a.Holds c A.coefficients := by
  have lhs (T : Type u) [CommRing T] [Algebra R T] (x : Fin (D.rank (D.source a.edge)) → T) :
      (a.target.natural A).run ((A.edge a.edge).run x) =
        ((a.target.matrix A.coefficients * A.coefficients.edge a.edge).map (algebraMap R T)).mulVec x := by
    rw [NaturalLinearMap.run_eq_mulVec, NaturalLinearMap.run_eq_mulVec, FrameAt.natural_matrix,
      Matrix.map_mul, Matrix.mulVec_mulVec]
    rfl
  have rhs (T : Type u) [CommRing T] [Algebra R T] (x : Fin (D.rank (D.source a.edge)) → T) :
      (NaturalLinearMap.ofMatrix (a.reference.map c)).run ((a.source.natural A).run x) =
        ((a.reference.map c * a.source.matrix A.coefficients).map (algebraMap R T)).mulVec x := by
    rw [(a.source.natural A).run_eq_mulVec, FrameAt.natural_matrix, Matrix.map_mul]
    change ((a.reference.map c).map (algebraMap R T)).mulVec
      (((a.source.matrix A.coefficients).map (algebraMap R T)).mulVec x) = _
    exact Matrix.mulVec_mulVec x ((a.reference.map c).map (algebraMap R T))
      ((a.source.matrix A.coefficients).map (algebraMap R T))
  constructor
  · intro h
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    simpa only [lhs, rhs] using h R x
  · intro h T _ _ x
    rw [lhs, rhs, show a.target.matrix A.coefficients * A.coefficients.edge a.edge =
      a.reference.map c * a.source.matrix A.coefficients from h]

/-- Test a written Law as a vector equation on all coefficient algebras. -/
def EquationHolds (c : k →+* R) (A : SemanticData D R) (p : TypedDiagramEquation D k) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : ∀ i, Fin (D.typedShape.rank (p.lawContext i)) → T),
    A.evalTyped c x p.left = A.evalTyped c x p.right

/-- The combined typed Laws are exactly the original Laws, the preservation
squares of the assigned translations and all declared parallel paths. -/
theorem Display.laws_iff (L : Display D k) (c : k →+* R) (A : SemanticData D R) :
    L.schema.LawsHold c A ↔
      (∀ i, EquationHolds c A (L.law i)) ∧
      (∀ i, EquationHolds c A (L.translation i).equation) ∧
      (∀ i, EquationHolds c A (L.path i).equation) := by
  have reindex : L.schema.LawsHold c A ↔ ∀ i, EquationHolds c A (L.schema.law i) :=
    ⟨fun h i T _ _ x => h T i x, fun h T _ _ i x => h i T x⟩
  rw [reindex]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · simpa only [Display.schema, Fin.addCases_left] using h (Fin.castAdd _ i)
    · simpa only [Display.schema, Fin.addCases_right, Fin.addCases_left] using
        h (Fin.natAdd L.lawCount (Fin.castAdd L.pathCount i))
    · simpa only [Display.schema, Fin.addCases_right] using
        h (Fin.natAdd L.lawCount (Fin.natAdd L.translationCount i))
  · rintro ⟨hl, ht, hp⟩
    apply Fin.addCases
    · intro i
      simpa only [Display.schema, Fin.addCases_left] using hl i
    · apply Fin.addCases
      · intro i
        simpa only [Display.schema, Fin.addCases_right, Fin.addCases_left] using ht i
      · intro i
        simpa only [Display.schema, Fin.addCases_right] using hp i

/-- The same coordinate presentation generated from the primitive data on both sides. -/
abbrev completePresentation (L : Display D k) (v : FixedValues D k) (F : FixedDiagram D k) :=
  (F.append L).generatedPresentation v

/-- Original degree, typed equations, designated values, actual frames and fixed
subdiagram squares, together with the original additional equalities and units. -/
def WrittenConditions (L : Display D k) (v : FixedValues D k) (F : FixedDiagram D k)
    (c : k →+* R) (A : SemanticData D R) : Prop :=
  A.coefficients.DegreeBounded ∧
  (∀ i, EquationHolds c A (L.law i)) ∧
  (∀ i, EquationHolds c A (L.translation i).equation) ∧
  (∀ i, EquationHolds c A (L.path i).equation) ∧
  (∀ f j, A.coefficients.primitive f.val j = MvPolynomial.map c (v f j)) ∧
  (∀ (T : Type u) [CommRing T] [Algebra R T] a (x : Fin (D.rank (D.fixedCarrier a)) → T),
    (A.frame a).run ((A.frameInverse a).run x) = x ∧ (A.frameInverse a).run ((A.frame a).run x) = x) ∧
  (∀ i, (F.arrow i).NaturalSquare c A) ∧
  (∀ i, MvPolynomial.eval₂ c A.coefficients.slot (L.additional i) = 0) ∧
  (∀ i, IsUnit (MvPolynomial.eval₂ c A.coefficients.slot (L.units i)))

/-- Scalar residuals at the complete generated presentation characterize exactly the
independent written diagram conditions, through all coefficient algebras and all input vectors. -/
theorem complete_semantic_iff (L : Display D k) (v : FixedValues D k) (F : FixedDiagram D k)
    (c : k →+* R) (A : SemanticData D R) :
    SemanticAdmissible (completePresentation L v F) c A ↔ WrittenConditions L v F c A := by
  constructor
  · rintro ⟨degree, eqs, frame, add, units⟩
    obtain ⟨laws, fixed⟩ := ((F.append L).generated_equations_iff v c A).mp eqs
    obtain ⟨law, translations, paths⟩ := (L.laws_iff c A).mp laws
    obtain ⟨extras, squares⟩ := (F.additional_iff L v c A.coefficients).mp ⟨add, units⟩
    exact ⟨degree, law, translations, paths, fixed, frame, fun i => ((F.arrow i).naturalSquare_iff c A).mpr (squares i), extras.1, extras.2⟩
  · rintro ⟨degree, law, translations, paths, fixed, frame, squares, add, units⟩
    have equations := ((F.append L).generated_equations_iff v c A).mpr
      ⟨(L.laws_iff c A).mpr ⟨law, translations, paths⟩, fixed⟩
    have extras := (F.additional_iff L v c A.coefficients).mpr ⟨⟨add, units⟩, fun i => ((F.arrow i).naturalSquare_iff c A).mp (squares i)⟩
    exact ⟨degree, equations, frame, extras.1, extras.2⟩

/-- The freely written input coefficients and unit inverses pass the actual assembly rule
precisely when their evaluation satisfies the source conditions and their chosen inverses work. -/
theorem complete_syntax_iff (L : Display D k) (v : FixedValues D k) (F : FixedDiagram D k)
    (c : k →+* R) (A : SyntaxData D R) (t : Fin L.unitCount → R) :
    SyntaxAdmissible (completePresentation L v F) c A t ↔ WrittenConditions L v F c A.evaluate ∧
      ∀ i, t i * MvPolynomial.eval₂ c A.slot (L.units i) = 1 := by
  let P := completePresentation L v F
  constructor
  · intro h
    exact ⟨(complete_semantic_iff L v F c A.evaluate).mp (evaluate_admissible P c ⟨A, t, h⟩),
      h.2.2.2.2⟩
  · rintro ⟨h, hinv⟩
    let sem : SemanticObject P c := ⟨A.evaluate, (complete_semantic_iff L v F c A.evaluate).mpr h⟩
    have terms := (extractObject P c sem).admissible
    change SyntaxAdmissible P c A.evaluate.coefficients _ at terms
    rw [coefficients_evaluate] at terms
    exact ⟨terms.1, terms.2.1, terms.2.2.1, terms.2.2.2.1, hinv⟩

/-- The original Law/translation/path/fixed-diagram input determines an invariant output groupoid
and the complete evaluation of the actual Definition 8.1 rules at that very presentation. -/
theorem generated_evaluation (L : Display D k) (v : FixedValues D k) (F : FixedDiagram D k)
    (c : k →+* R) (extra : F.AdditionalInvariant L v c) :
    (∀ A, SemanticAdmissible (completePresentation L v F) c A ↔ WrittenConditions L v F c A) ∧
    ComparisonInvariant (data (completePresentation L v F) c) (predicates (completePresentation L v F) c) ∧
    (ruleEvaluation (completePresentation L v F) c).IsEquivalence :=
  ⟨complete_semantic_iff L v F c, F.evaluation L v c extra⟩

/-- The expanded sort graph contains the state components, frames and inverse frames.
The quotient uses the written parallel paths of this graph. -/
def expandedSortDiagram (L : Display D k) (v : FixedValues D k) (F : FixedDiagram D k)
    (c : k →+* R) (A : SemanticObject (completePresentation L v F) c)
    (T : Type u) [CommRing T] [Algebra R T] : CategoryTheory.Quotient L.Rel ⥤ ModuleCat T := by
  obtain ⟨hd, hL, hT, hp, hf, frame, _, hA, hu⟩ := (complete_semantic_iff L v F c A.val).mp A.property
  exact L.diagram v c ⟨A.val, hd,
    (L.schema.generated_equations_iff v c A.val).mpr ⟨(L.laws_iff c A.val).mpr ⟨hL,hT,hp⟩, hf⟩,
    frame, hA, hu⟩ T

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram
