import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramTerminals

/-! # Native context and arbitrary theory comparisons for finite polynomial candidates

The consumers retain actual native models, every natural linear preserving
map, and the original endpoint ranks. Existing polynomial coefficient/context
families and E22 supply the whole comparison and transport constructions.
This leaf separates these consumers from their accepted arithmetic and Law
retyping foundations to keep the physical single-file verification bounded.
-/

open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} {v : P.shape.Vertex}
  (U : DeclarationContext (diagramPresentation P v))
  {rank : (Selected.signature U).SortType → ℕ}

/-- Recover the original selected-theory model from its literal polynomial
Law retyping. The original independent natural structure remains unchanged. -/
def selectedEquationModelInverse
    (A : NaturalModel R (equationTheory (selectedEquation U)) rank) :
    NaturalModel R (Selected.theory U) rank :=
  ⟨A.val, fun K _ _ l => by
    rw [← selectedEquation_toLaw U l]
    exact A.property K l⟩

/-- Returning to the original selected theory after retyping recovers the
whole independent model, with proof irrelevance confined to its Law proofs. -/
theorem selectedEquationModel_inverse
    (A : NaturalModel R (Selected.theory U) rank) :
    selectedEquationModelInverse U (selectedEquationModel U A) = A := Subtype.ext rfl

/-- The reverse round trip likewise preserves every original natural operation. -/
theorem selectedEquationModelInverse_inverse
    (A : NaturalModel R (equationTheory (selectedEquation U)) rank) :
    selectedEquationModel U (selectedEquationModelInverse U A) = A := Subtype.ext rfl

/-- At each original context these are all independent native natural models,
not only models selected as images of generated polynomial candidates. -/
def selectedEquationModelEquiv :
    NaturalModel R (Selected.theory U) rank ≃
      NaturalModel R (equationTheory (selectedEquation U)) rank where
  toFun := selectedEquationModel U
  invFun := selectedEquationModelInverse U
  left_inv := selectedEquationModel_inverse U
  right_inv := selectedEquationModelInverse_inverse U

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialTermRuleTransport

open CategoryTheory MvPolynomial PolynomialRealizations PolynomialExpressionRules

variable {R I J : Type u} [CommRing R]

/-- Actual variable renaming is the special case of target-tree substitution
whose replacement trees are individual original variables. -/
theorem polynomialSubstitution_rename_evaluate (f : I → J)
    {t : arithmeticShape.TypeName} (e : RuleExpr (arithmeticRules R I) t) :
    evaluate ((polynomialSubstitution (fun i => (X (f i) : MvPolynomial J R))).expression e) =
      MvPolynomial.rename f (evaluate e) := by
  rw [polynomialSubstitution_evaluate]
  rfl

variable {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ}
  {Γ : List S.signature.SortType} {s : S.signature.SortType}

/-- Quote the actual replacement term and then substitute the original typed
input-coordinate correspondence as target arithmetic trees. The source and
target sort vocabularies, slot counts and replacement arities may differ. -/
def interpretationTermTree (i : Interpretation S T) (A : NaturalModel R T rank)
    (t : Term S.signature Γ s) (j : Fin (rank (i.onSort s))) :=
  (polynomialSubstitution (fun p =>
    (X ((restrictionInputEquiv i.onSort rank Γ).symm p) :
      MvPolynomial (InputCoordinate (rank ∘ i.onSort) Γ) R))).expression
    (quote (A.val.termPolynomial (i.translation.term t) j))

/-- The generated arithmetic tree recovers the original whole interpreted
term polynomial, as extracted from the native all-algebra model pullback. -/
theorem interpretationTermTree_evaluate (i : Interpretation S T) (A : NaturalModel R T rank)
    (t : Term S.signature Γ s) (j : Fin (rank (i.onSort s))) :
    evaluate (interpretationTermTree i A t j) =
      (A.interpretationPullback i).val.termPolynomial t j := by
  unfold interpretationTermTree
  rw [polynomialSubstitution_rename_evaluate, evaluate_quote]
  exact (A.interpretationPullback_termPolynomial i t j).symm

/-- All actual coefficient-algebra evaluations of the generated replacement
agree with the original native Part I evaluator, including strict bindings. -/
theorem interpretationTermTree_aeval (i : Interpretation S T) (A : NaturalModel R T rank)
    (t : Term S.signature Γ s) (j : Fin (rank (i.onSort s)))
    (K : Type u) [CommRing K] [Algebra R K]
    (xs : Assignment (fun a => Fin (rank (i.onSort a)) → K) Γ) :
    MvPolynomial.aeval (assignmentCoordinatesEquiv (rank ∘ i.onSort) K Γ xs)
      (evaluate (interpretationTermTree i A t j)) =
      t.totalValue ((A.interpretationPullback i).evaluate K).obj xs j := by
  rw [interpretationTermTree_evaluate]
  exact (A.interpretationPullback i).val.termPolynomial_aeval t K xs j

/-- Arbitrary coefficient maps commute with every whole interpreted-tree
normal form. The proof uses the original native pullback/base-change equality,
so neither a degree-truncation assumption nor flatness is introduced. -/
theorem interpretationTermTree_baseChange {R' : Type u} [CommRing R']
    (i : Interpretation S T) (A : NaturalModel R T rank) (b : R →+* R')
    (t : Term S.signature Γ s) (j : Fin (rank (i.onSort s))) :
    evaluate (interpretationTermTree i (A.baseChange b) t j) =
      MvPolynomial.map b (evaluate (interpretationTermTree i A t j)) := by
  rw [interpretationTermTree_evaluate, interpretationTermTree_evaluate,
    NaturalModel.interpretationPullback_baseChange]
  exact (A.interpretationPullback i).val.termPolynomial_baseChange b t j

end SHIGURE.ConstrainedChanges.PolynomialTermRuleTransport

namespace SHIGURE.ConstrainedChanges.PolynomialTermRuleTransport

open CategoryTheory MvPolynomial PolynomialRealizations PolynomialExpressionRules

variable {R R' I : Type u} [CommRing R] [CommRing R']

/-- The legacy coefficient RuleMap's explicit target-tree adapter preserves
evaluation by its original primitive soundness, including every nullary rule. -/
theorem coefficientAdapter_evaluate (b : R →+* R')
    {t : arithmeticShape.TypeName} (e : RuleExpr (arithmeticRules R I) t) :
    evaluate ((coefficientRuleMap b).toExpressionSubstitution.expression e) =
      MvPolynomial.map b (evaluate e) :=
  ruleEvaluates_unique (evaluate_evaluates _)
    ((coefficientRuleMap b).toExpressionSubstitution.expression_evaluates _
      (coefficientRuleMap b).toExpressionSubstitution_sound (evaluate_evaluates e))

variable {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ} {Γ : List S.signature.SortType} {s : S.signature.SortType}

/-- The same-shape coefficient adapter and the actual heterogeneous
interpretation-tree construction give exactly the same whole polynomial value.
This is the native evaluator square required before transporting all candidates. -/
theorem interpretationTermTree_coefficientAdapter (b : R →+* R')
    (i : Interpretation S T) (A : NaturalModel R T rank)
    (t : Term S.signature Γ s) (j : Fin (rank (i.onSort s))) :
    evaluate ((coefficientRuleMap b).toExpressionSubstitution.expression
      (interpretationTermTree i A t j)) =
        evaluate (interpretationTermTree i (A.baseChange b) t j) :=
  (coefficientAdapter_evaluate b _).trans (interpretationTermTree_baseChange i A b t j).symm

end SHIGURE.ConstrainedChanges.PolynomialTermRuleTransport

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} {a b : P.shape.Vertex}
  {I : Interpretation (diagramPresentation P a).theory (diagramPresentation P b).theory}
  {U Ub : DeclarationContext (diagramPresentation P a)}
  {V Vb : DeclarationContext (diagramPresentation P b)}
  (small : RepresentativeSupported I U V) (large : RepresentativeSupported I Ub Vb)
  (hU : U ≤ Ub) (hV : V ≤ Vb)
  {m : (Selected.signature Ub).SortType → ℕ}
  {n : (Selected.signature Vb).SortType → ℕ}
  {A : NaturalModel R (Selected.theory Ub) m} {B : NaturalModel R (Selected.theory Vb) n}

/-- Restrict every original independent natural linear map and then connect
it to the finite input's selected polynomial equation theories. The original
representative and all actual derivation supports are inputs at their native types. -/
def supportedEquationChange
    (H : NaturalLinearPrimitiveChange large.restrictedInterpretation A B) :=
  selectedEquationChange U V small.restrictedInterpretation
    (H.contextRestrict small large hU hV)

/-- Every retained state value is the original component, on every coefficient
algebra. This quantifies every original Hom, including noninvertible maps. -/
theorem supportedEquationChange_apply
    (H : NaturalLinearPrimitiveChange large.restrictedInterpretation A B)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName U)
    (x : Fin (m ((Selected.namesOfLE hU).onSort s)) → K) :
    (supportedEquationChange small large hU hV H).val.app K s x =
      H.val.app K ((Selected.namesOfLE hU).onSort s) x := rfl

/-- Shared original parameter/value identities are preserved by the same
native restriction, independently of whether a chosen fixed block covers them. -/
theorem supportedEquationChange_shared
    (H : NaturalLinearPrimitiveChange large.restrictedInterpretation A B)
    (fixed : Set (Selected.SortName Ub))
    (ranks : ∀ s ∈ fixed, n (large.restrictedInterpretation.onSort s) = m s)
    (fixes : fixesSharedSorts fixed ranks H.val) :
    fixesSharedSorts ((Selected.namesOfLE hU).onSort ⁻¹' fixed)
      (fun s hs => ranks ((Selected.namesOfLE hU).onSort s) hs)
      (supportedEquationChange small large hU hV H).val :=
  restrictSupportedLinearFamily_fixesSharedSorts small large hU hV H.val fixed ranks fixes

/-- The full original fixed primitive reduct is retained alongside the raw
state restriction. No coefficient-only equality substitutes for the fixed model. -/
theorem supportedEquationModel_fixed {F : Signature.{u}}
    [IsEmpty F.Rel] [IsEmpty F.Partial] {r : F.SortType → ℕ}
    (names : SignatureNames F (Selected.signature U))
    (same : ∀ s, m ((Selected.namesOfLE hU).onSort (names.onSort s)) = r s)
    (fixed : NaturalStructure R F r) :
    FixedPolynomialReduct names same (selectedEquationModel U (A.contextRestrict hU)).val fixed ↔
      FixedPolynomialReduct ((Selected.namesOfLE hU).comp names) same A.val fixed :=
  A.contextRestrict_fixedPolynomialReduct hU names same fixed

/-- Arbitrary coefficient maps commute with the whole retained original
state family, after both native supported restriction and Law retyping. -/
theorem supportedEquationChange_baseChange {S : Type u} [CommRing S]
    (H : NaturalLinearPrimitiveChange large.restrictedInterpretation A B) (c : R →+* S) :
    (supportedEquationChange small large hU hV (H.baseChange c)).val =
      (supportedEquationChange small large hU hV H).val.semanticBaseChange c :=
  restrictSupportedLinearFamily_baseChange small large hU hV H.val c

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} {a b : P.shape.Vertex}
  (U : DeclarationContext (diagramPresentation P a))
  (V : DeclarationContext (diagramPresentation P b))
  (I : Interpretation (Selected.theory U) (Selected.theory V))
  {m : (Selected.signature U).SortType → ℕ} {n : (Selected.signature V).SortType → ℕ}
  (A : NaturalModel R (Selected.theory U) m) (B : NaturalModel R (Selected.theory V) n)

/-- Every original natural interpreted Hom is recovered in both directions
by the literal Law retyping. This covers all rectangular and noninvertible maps,
not just the chosen generated source/target vertex candidates. -/
def selectedEquationChangeEquiv :
    NaturalLinearPrimitiveChange I A B ≃
      NaturalLinearPrimitiveChange (selectedEquationInterpretation U V I)
        (selectedEquationModel U A) (selectedEquationModel V B) where
  toFun := selectedEquationChange U V I
  invFun H := ⟨H.val, fun K _ _ => {
    total := (H.property K).total
    quantity := (H.property K).quantity
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p
    partialValue p := isEmptyElim p }⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The inverse correspondence keeps the original entire all-algebra state
family, so a shared parameter component cannot be lost by changing Law names. -/
theorem selectedEquationChangeEquiv_symm_val
    (H : NaturalLinearPrimitiveChange (selectedEquationInterpretation U V I)
      (selectedEquationModel U A) (selectedEquationModel V B)) :
    ((selectedEquationChangeEquiv U V I A B).symm H).val = H.val := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} {v : P.shape.Vertex}
  {U V : DeclarationContext (diagramPresentation P v)}
  {rank : (Selected.signature V).SortType → ℕ}
  (inside : U ≤ V)

/-- The complete raw vertex record is restricted by the original native
name reduct and generic coefficient extraction. No degree or Law proof is
part of this raw data action. -/
def supportedRecordValue (C : CoefficientStructure R (Selected.signature V) rank) :
    CoefficientStructure R (Selected.signature U) (rank ∘ (Selected.namesOfLE inside).onSort) :=
  (C.toNatural.restrict (Selected.namesOfLE inside)).coefficients

/-- Full primitive degree bounds are inherited from the original record,
with no truncation of intermediate polynomials. -/
theorem supportedRecordValue_bounded
    (C : CoefficientStructure R (Selected.signature V) rank)
    (degree : PrimitiveDegreeBounds (Selected.signature V))
    (bounded : C.HasDegreeBounds degree) :
    (supportedRecordValue inside C).HasDegreeBounds (degree.restrict (Selected.namesOfLE inside)) := by
  have original : C.toNatural.HasDegreeBounds degree := by
    change C.toNatural.coefficients.HasDegreeBounds degree
    rw [CoefficientStructure.coefficients_toNatural]
    exact bounded
  exact original.restrict (Selected.namesOfLE inside)

/-- Source root-domain coefficient equations construct their actual native
selected-theory model. This is the original Law retyping inverse, not a
finished restricted-model certificate supplied by the caller. -/
def recordSelectedModel (C : CoefficientStructure R (Selected.signature V) rank)
    (laws : ∀ l j ν, coeff ν ((selectedEquation V l).residual C.toNatural j) = 0) :
    NaturalModel R (Selected.theory V) rank :=
  selectedEquationModelInverse V
    (naturalModelOfResidualCoefficients (selectedEquation V) C.toNatural laws)

/-- Restriction and original Law retyping construct the target model from
exactly the source root-domain tests. -/
def restrictedRecordModel (C : CoefficientStructure R (Selected.signature V) rank)
    (laws : ∀ l j ν, coeff ν ((selectedEquation V l).residual C.toNatural j) = 0) :=
  selectedEquationModel U ((recordSelectedModel C laws).contextRestrict inside)

/-- The entire constructed target model has the actual native raw reduct. -/
theorem restrictedRecordModel_val (C : CoefficientStructure R (Selected.signature V) rank)
    (laws : ∀ l j ν, coeff ν ((selectedEquation V l).residual C.toNatural j) = 0) :
    (restrictedRecordModel inside C laws).val = C.toNatural.restrict (Selected.namesOfLE inside) := rfl

/-- The target's full primitive coefficients are precisely the raw record
restriction, before any arithmetic candidate has been quoted. -/
theorem restrictedRecordModel_coefficients (C : CoefficientStructure R (Selected.signature V) rank)
    (laws : ∀ l j ν, coeff ν ((selectedEquation V l).residual C.toNatural j) = 0) :
    (restrictedRecordModel inside C laws).val.coefficients = supportedRecordValue inside C := rfl

/-- Every selected original Law residual is zero at every monomial. This
closes the target assembly's Law domain from the source assembly's own tests. -/
theorem supportedRecordValue_laws (C : CoefficientStructure R (Selected.signature V) rank)
    (laws : ∀ l j ν, coeff ν ((selectedEquation V l).residual C.toNatural j) = 0) :
    ∀ l j ν, coeff ν ((selectedEquation U l).residual (supportedRecordValue inside C).toNatural j) = 0 := by
  let A := restrictedRecordModel inside C laws
  have recovered : (supportedRecordValue inside C).toNatural = A.val :=
    NaturalStructure.toNatural_coefficients A.val
  rw [recovered]
  exact (equationTheory_holds_all_iff_coeff_zero (selectedEquation U) A.val).1 A.property

/-- The source root-domain tests therefore generate an actual target
arithmetic-record candidate with its genuine final assembly domain. -/
def supportedRecordCandidate (C : CoefficientStructure R (Selected.signature V) rank)
    (degree : PrimitiveDegreeBounds (Selected.signature V))
    (bounded : C.HasDegreeBounds degree)
    (laws : ∀ l j ν, coeff ν ((selectedEquation V l).residual C.toNatural j) = 0) :=
  primitiveRecordCandidate (degree.restrict (Selected.namesOfLE inside)) (selectedEquation U)
    (supportedRecordValue inside C) (supportedRecordValue_bounded inside C degree bounded)
    (supportedRecordValue_laws inside C laws)

/-- Whole candidate evaluation recovers all target primitive polynomials,
including the full retained coefficient arrays. -/
theorem supportedRecordCandidate_evaluate (C : CoefficientStructure R (Selected.signature V) rank)
    (degree : PrimitiveDegreeBounds (Selected.signature V))
    (bounded : C.HasDegreeBounds degree)
    (laws : ∀ l j ν, coeff ν ((selectedEquation V l).residual C.toNatural j) = 0) :
    (supportedRecordCandidate inside C degree bounded laws).eval = supportedRecordValue inside C :=
  primitiveRecordCandidate_eval _ _ _ _ _

/-- Arbitrary coefficient change and the raw native context action commute
on every primitive coefficient, before degree and Law domains are tested. -/
theorem supportedRecordValue_baseChange {S : Type u} [CommRing S]
    (C : CoefficientStructure R (Selected.signature V) rank) (b : R →+* S) :
    supportedRecordValue inside (C.map b) = (supportedRecordValue inside C).map b := by
  unfold supportedRecordValue
  rw [CoefficientStructure.toNatural_map, ← NaturalStructure.restrict_baseChange,
    NaturalStructure.coefficients_baseChange]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext

variable {Q : PrimitivePresentation.{u}} {U V : DeclarationContext Q}
  (inside : U ≤ V) (rank : (Selected.signature V).SortType → ℕ)

/-- Lift a retained primitive output slot to its original output position.
Selected declarations preserve every original input and output position. -/
def selectedSlotLift :
    PrimitiveOutputSlot (Selected.signature U) (rank ∘ (Selected.namesOfLE inside).onSort) →
      PrimitiveOutputSlot (Selected.signature V) rank
  | .inl ⟨f, j⟩ => .inl ⟨⟨f.val, inside f.property⟩, j⟩
  | .inr ⟨q, j⟩ => .inr ⟨⟨q.val, inside q.property⟩, j⟩

/-- Primitive-slot retention is read from the original declaration context,
with the original operation/quantity tag. It does not inspect generated values. -/
def slotRetained : PrimitiveOutputSlot (Selected.signature V) rank → Prop
  | .inl ⟨f, _⟩ => Declaration.total f.val ∈ U.declarations
  | .inr ⟨q, _⟩ => Declaration.quantity q.val ∈ U.declarations

/-- All target slots are exactly the retained original slots, including their
full output coordinates. This is the finite tuple selection used by assembly. -/
def selectedSlotEquiv :
    PrimitiveOutputSlot (Selected.signature U) (rank ∘ (Selected.namesOfLE inside).onSort) ≃
      {s : PrimitiveOutputSlot (Selected.signature V) rank // slotRetained (U := U) rank s} where
  toFun s := match s with
    | .inl ⟨f, j⟩ => ⟨.inl ⟨⟨f.val, inside f.property⟩, j⟩, f.property⟩
    | .inr ⟨q, j⟩ => ⟨.inr ⟨⟨q.val, inside q.property⟩, j⟩, q.property⟩
  invFun s := match s with
    | ⟨.inl ⟨f, j⟩, kept⟩ => .inl ⟨⟨f.val, kept⟩, j⟩
    | ⟨.inr ⟨q, j⟩, kept⟩ => .inr ⟨⟨q.val, kept⟩, j⟩
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨s, hs⟩; cases s <;> rfl

/-- The tuple selection has the literal original slot as its ambient value. -/
theorem selectedSlotEquiv_val
    (s : PrimitiveOutputSlot (Selected.signature U) (rank ∘ (Selected.namesOfLE inside).onSort)) :
    (selectedSlotEquiv inside rank s).val = selectedSlotLift inside rank s := by
  cases s <;> rfl

/-- The same original coordinate equivalence renames the full polynomial at
each retained slot. Different retained signatures and arity enumerations are
kept distinct, including repeated input sorts and nullary operations. -/
def selectedSlotVariables
    (s : PrimitiveOutputSlot (Selected.signature U) (rank ∘ (Selected.namesOfLE inside).onSort)) :
    s.variables (Selected.signature U) (rank ∘ (Selected.namesOfLE inside).onSort) ≃
      (selectedSlotLift inside rank s).variables (Selected.signature V) rank := by
  cases s with
  | inl f => exact totalRestrictionInputEquiv (Selected.namesOfLE inside) rank f.1
  | inr q => exact quantityRestrictionInputEquiv (Selected.namesOfLE inside) rank q.1

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} {v : P.shape.Vertex}
  {U V : DeclarationContext (diagramPresentation P v)}
  {rank : (Selected.signature V).SortType → ℕ}
  (inside : U ≤ V)

/-- The entire retained target record is obtained by selecting its original
source slot and renaming its actual full input polynomial. This is the value
identity consumed by the heterogeneous assembly open tree. -/
theorem supportedRecordValue_slot
    (C : CoefficientStructure R (Selected.signature V) rank)
    (s : PrimitiveOutputSlot (Selected.signature U) (rank ∘ (Selected.namesOfLE inside).onSort)) :
    coefficientStructureSlotEquiv R (supportedRecordValue inside C) s =
      MvPolynomial.rename (selectedSlotVariables inside rank s).symm
        (coefficientStructureSlotEquiv R C (selectedSlotLift inside rank s)) := by
  cases s with
  | inl f =>
    change (C.toNatural.restrict (Selected.namesOfLE inside)).coefficients.total f.1 f.2 = _
    rw [NaturalStructure.coefficients_restrict_total, CoefficientStructure.coefficients_toNatural]
    rfl
  | inr q =>
    change (C.toNatural.restrict (Selected.namesOfLE inside)).coefficients.quantity q.1 q.2 = _
    rw [NaturalStructure.coefficients_restrict_quantity, CoefficientStructure.coefficients_toNatural]
    rfl

/-- The target assembly placeholder is the position of that exact retained
source slot in the existing finite dependent tuple enumeration. -/
def selectedAssemblyInput
    (j : Fin (Nat.card (PrimitiveOutputSlot (Selected.signature U)
      (rank ∘ (Selected.namesOfLE inside).onSort)))) :
    Fin (Nat.card (PrimitiveOutputSlot (Selected.signature V) rank)) :=
  primitiveOutputSlotEnumeration (selectedSlotLift inside rank
    ((primitiveOutputSlotEnumeration (sig := Selected.signature U)
      (rank := rank ∘ (Selected.namesOfLE inside).onSort)).symm j))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k}

/-- The actual polynomial family over the given coefficient ring; all quotient
theory arrows and all natural S-linear maps are retained by the owning API. -/
abbrev polynomialTotalSemantics (R : Type u) [CommRing R] :
    TheorySemantics PolynomialTheory.{u} :=
  (polynomialRows.row (CommRingCat.of R)).toPseudoFunctor'

/-- The finite input's original equation theory is an object of the full
polynomial theory subcategory, without restricting its interpretation arrows. -/
def diagramPolynomialTheory (P : PolynomialDiagramSpec k) (v : P.shape.Vertex) :
    PolynomialTheory.{u} := ⟨P.theory v, inferInstance, inferInstance⟩

/-- A whole finite-diagram vertex uses its independently supplied natural model
in the actual total category, before taking coefficient arrays or a core. -/
def diagramTotalModel (D : SemanticDiagram P R) (v : P.shape.Vertex) :
    TotalCategory (polynomialTotalSemantics R) :=
  ⟨diagramPolynomialTheory P v, ⟨P.rank v, D.models v⟩⟩

/-- Every independent finite-diagram edge is an actual theory-changing arrow.
The existing all-Hom equivalence is applied to its original state family. -/
def diagramTotalChange (D : SemanticDiagram P R) (e : P.shape.Edge) :
    diagramTotalModel D e.1 ⟶ diagramTotalModel D e.2.1 :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation (P.interpretation e)),
    naturalChangeHomEquiv (P.interpretation e) (D.models e.1) (D.models e.2.1) (D.edge e)⟩

/-- The actual quotient arrow of the original representative remains the base
of the total change; its sort map may be noninjective and nonidentity. -/
theorem diagramTotalChange_base (D : SemanticDiagram P R) (e : P.shape.Edge) :
    (diagramTotalChange D e).base =
      ObjectProperty.homMk (Theory.ofInterpretation (P.interpretation e)) := rfl

/-- On all coefficient algebras the complete original state map is retained.
In particular no invertibility of an edge is inferred from a base isomorphism. -/
theorem diagramTotalChange_state (D : SemanticDiagram P R) (e : P.shape.Edge)
    (K : Type u) [CommRing K] [Algebra R K] (s : (P.signature e.1).SortType)
    (x : Fin (P.rank e.1 s) → K) :
    (diagramTotalChange D e).fiber.val.app K s x = (D.edge e).val.app K s x := rfl

/-- Every independent native whole-model isomorphism gives an isomorphism in
the actual all-Hom natural-model category, with both original linear families. -/
def naturalModelCategoryIso {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {A B : NaturalModel R T rank}
    (a : NaturalLinearModelIso A B) :
    (⟨rank, A⟩ : NaturalModels R T) ≅ ⟨rank, B⟩ where
  hom := NaturalModels.homOfNative a.hom (fun K _ _ => (a.modelIso K).hom)
    (fun _ _ _ _ _ => rfl)
  inv := NaturalModels.homOfNative a.inv (fun K _ _ => (a.modelIso K).inv)
    (fun _ _ _ _ _ => rfl)
  hom_inv_id := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    exact a.toNaturalLinearStateIso.inv_hom_apply K s x
  inv_hom_id := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    exact a.toNaturalLinearStateIso.hom_inv_apply K s x

/-- One whole-diagram vertex comparison is used at all of its incident edges.
The existing theory unit supplies the identity-theory pullback comparison. -/
def diagramTotalEndpoint {D E : SemanticDiagram P R} (a : WholeDiagramComparison D E)
    (v : P.shape.Vertex) :
    TotalEndpointIso (polynomialTotalSemantics R) (diagramTotalModel D v) (diagramTotalModel E v) where
  theoryIso := Iso.refl _
  stateIso := naturalModelCategoryIso (a.vertexIso v) ≪≫
    (polynomialCoefficientFamily.theoryUnit (CommRingCat.of R) (diagramPolynomialTheory P v)).app
      ⟨P.rank v, E.models v⟩

/-- Both comparisons at an original generator are read from the same global
vertex family. Distinct incident edges never receive independent endpoint choices. -/
def diagramTotalComparisons {D E : SemanticDiagram P R} (a : WholeDiagramComparison D E)
    (e : P.shape.Edge) : TotalComparisonData (polynomialTotalSemantics R)
      (diagramTotalModel D e.1) (diagramTotalModel D e.2.1)
      (diagramTotalModel E e.1) (diagramTotalModel E e.2.1) :=
  ⟨diagramTotalEndpoint a e.1, diagramTotalEndpoint a e.2.1⟩

/-- The common fixed translation gives its literal theory square. The state
square remains a separate obligation, with its actual κ and transport. -/
theorem diagramTotalComparisons_theory {D E : SemanticDiagram P R}
    (a : WholeDiagramComparison D E) (e : P.shape.Edge) :
    (diagramTotalComparisons a e).TheorySquare (diagramTotalChange D e) (diagramTotalChange E e) := by
  change (diagramTotalChange D e).base ≫ 𝟙 _ = 𝟙 _ ≫ (diagramTotalChange E e).base
  rw [Category.comp_id, Category.id_comp]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

variable {R : Type u} [CommRing R]
  {X₀ X₁ Y₀ Y₁ : TotalCategory (polynomialTotalSemantics R)}

/-- Native composition with an equality of model objects reads the exact
induced rank cast. Abstracting the indexed object family avoids expanding
its particular theory pullback while retaining the original transport. -/
theorem naturalModelTransport_apply {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {ι : Type*} (models : ι → NaturalModels R T) {i j : ι} (same : i = j)
    {A : NaturalModels R T} (f : A ⟶ models i)
    (K : Type u) [CommRing K] [Algebra R K] (s : T.signature.SortType)
    (x : Fin (A.1 s) → K) :
    (f ≫ eqToHom (congrArg models same)).val.app K s x =
      cast (congrArg (fun t => Fin ((models t).1 s) → K) same) (f.val.app K s x) := by
  cases same
  rw [eqToHom_refl, Category.comp_id]
  rfl

/-- The complete state equation at arbitrary polynomial theory endpoints is
checked on every algebra and every original state vector. Both actual κ maps
remain in leftState/rightState, and the theory-square rank cast is explicit.
The quotient theory arrows and both independent theory isomorphisms are arbitrary. -/
theorem polynomialStateSquare_iff_forall
    (d : TotalComparisonData (polynomialTotalSemantics R) X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) (q : d.TheorySquare h h') :
    d.StateSquare h h' q ↔
      ∀ (K : Type u) [CommRing K] [Algebra R K] (s : X₀.base.obj.signature.SortType)
        (x : Fin (X₀.fiber.1 s) → K),
        cast (congrArg
          (fun f : X₀.base ⟶ Y₁.base =>
            Fin ((((polynomialTotalSemantics R).map f.op.toLoc).toFunctor.obj Y₁.fiber).1 s) → K)
          q.symm) ((d.rightState h').val.app K s x) =
            (d.leftState h).val.app K s x := by
  constructor
  · intro same K inst alg s x
    have point := congrArg (fun f : X₀.fiber ⟶
        ((polynomialTotalSemantics R).map (h.base ≫ d.target.theoryIso.hom).op.toLoc).toFunctor.obj
          Y₁.fiber => f.val.app K s x) same
    have readout := naturalModelTransport_apply
      (fun f : X₀.base ⟶ Y₁.base =>
        (((polynomialTotalSemantics R).map f.op.toLoc).toFunctor.obj Y₁.fiber :
          NaturalModels R X₀.base.obj)) q.symm (d.rightState h') K s x
    exact readout.symm.trans point
  · intro same
    apply NaturalModels.hom_ext
    intro K inst alg s x
    have readout := naturalModelTransport_apply
      (fun f : X₀.base ⟶ Y₁.base =>
        (((polynomialTotalSemantics R).map f.op.toLoc).toFunctor.obj Y₁.fiber :
          NaturalModels R X₀.base.obj)) q.symm (d.rightState h') K s x
    exact readout.trans (same K s x)

/-- Every tuple of independent endpoint isomorphisms satisfying the original
all-algebra equation yields its actual whole arrow comparison. This consumes
E22's full equivalence rather than building another comparison category. -/
def polynomialArrowComparison
    (d : TotalComparisonData (polynomialTotalSemantics R) X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) (q : d.TheorySquare h h')
    (square : ∀ (K : Type u) [CommRing K] [Algebra R K]
      (s : X₀.base.obj.signature.SortType) (x : Fin (X₀.fiber.1 s) → K),
      cast (congrArg
        (fun f : X₀.base ⟶ Y₁.base =>
          Fin ((((polynomialTotalSemantics R).map f.op.toLoc).toFunctor.obj Y₁.fiber).1 s) → K)
        q.symm) ((d.rightState h').val.app K s x) = (d.leftState h).val.app K s x) :
    Arrow.mk h ≅ Arrow.mk h' :=
  totalComparisonArrowIsoEquiv (polynomialTotalSemantics R) h h'
    ⟨d, q, (polynomialStateSquare_iff_forall d h h' q).2 square⟩

/-- The source of the comparison is the original independent theory
isomorphism, including nonidentity sort maps. -/
theorem polynomialArrowComparison_source_theory
    (d : TotalComparisonData (polynomialTotalSemantics R) X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) (q : d.TheorySquare h h')
    (square) :
    (polynomialArrowComparison d h h' q square).hom.left.base = d.source.theoryIso.hom := rfl

/-- The target component comes from the same independent target vertex;
κ and the separately supplied source endpoint do not replace that choice. -/
theorem polynomialArrowComparison_target_theory
    (d : TotalComparisonData (polynomialTotalSemantics R) X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) (q : d.TheorySquare h h')
    (square) :
    (polynomialArrowComparison d h h' q square).hom.right.base = d.target.theoryIso.hom := rfl

end SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

open CategoryTheory PolynomialRealizations SemanticChanges

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ} {A B : NaturalModel R T rank}

/-- Every isomorphism of the actual all-Hom model category recovers its two
independent natural linear families and original primitive equations. -/
def naturalModelCategoryIsoInverse
    (e : (⟨rank, A⟩ : NaturalModels R T) ≅ ⟨rank, B⟩) : NaturalLinearModelIso A B where
  hom := e.hom.val
  inv := e.inv.val
  hom_inv_id := congrArg Subtype.val e.hom_inv_id
  inv_hom_id := congrArg Subtype.val e.inv_hom_id
  total_comm K _ _ f xs := by
    have values : (e.hom.realModelHom K).hom.onSort = e.hom.val.app K := by
      funext s x
      exact NaturalLinearPrimitiveChange.realModelHom_apply e.hom K s x
    have comm := (e.hom.realModelHom K).hom.total_comm f xs
    rw [values] at comm
    exact comm
  quantity_comm K _ _ q xs := by
    have values : (e.hom.realModelHom K).hom.onSort = e.hom.val.app K := by
      funext s x
      exact NaturalLinearPrimitiveChange.realModelHom_apply e.hom K s x
    have comm := (e.hom.realModelHom K).hom.quantity_comm q xs
    rw [values] at comm
    exact comm

/-- Whole native-category isomorphisms and original independent natural
isomorphisms are inverse correspondences, before applying matrix extraction. -/
def naturalModelCategoryIsoEquiv :
    NaturalLinearModelIso A B ≃ ((⟨rank, A⟩ : NaturalModels R T) ≅ ⟨rank, B⟩) where
  toFun := naturalModelCategoryIso
  invFun := naturalModelCategoryIsoInverse
  left_inv a := by apply NaturalLinearModelIso.ext <;> rfl
  right_inv e := by apply Iso.ext; apply Subtype.ext; rfl

/-- Transport an independent natural model by the given equality of its
prescribed ranks. No equality of ranks is inferred from module invertibility. -/
def modelAtRank (B : NaturalModels R T) (rank : T.signature.SortType → ℕ)
    (same : B.1 = rank) : NaturalModel R T rank := same ▸ B.2

/-- The rank transport is a literal equality of whole sigma objects. -/
theorem modelAtRank_sigma (B : NaturalModels R T) (rank : T.signature.SortType → ℕ)
    (same : B.1 = rank) :
    (⟨rank, modelAtRank B rank same⟩ : NaturalModels R T) = B := by
  cases same
  rfl

/-- Normalize an arbitrary native endpoint isomorphism at its supplied original
rank equality. This is valid in zero rings and at zero rank as well. -/
def isoAtRank {A B : NaturalModels R T} (same : B.1 = A.1) (e : A ≅ B) :
    NaturalLinearModelIso A.2 (modelAtRank B A.1 same) :=
  naturalModelCategoryIsoInverse
    (e ≪≫ (eqToIso (modelAtRank_sigma B A.1 same)).symm)

/-- All full GL components of an arbitrary normalized original endpoint are
extracted by the existing native-linear-isomorphism classification. -/
def isoAtRankMatrices {A B : NaturalModels R T} (same : B.1 = A.1) (e : A ≅ B) :
    PolynomialBasisFamily R A.1 :=
  (isoAtRank same e).toNaturalLinearStateIso.toBasisFamily

/-- At identical prescribed ranks the extracted full matrices recover every
original native map on every algebra. The generic normalization proof remains
abstract, avoiding expansion of polynomial models and their Law proofs. -/
theorem isoAtRankMatrices_hom {A B : NaturalModels R T} (same : B.1 = A.1) (e : A ≅ B)
    (K : Type u) [CommRing K] [Algebra R K] (s : T.signature.SortType)
    (x : Fin (A.1 s) → K) (j : Fin (A.1 s)) :
    (isoAtRankMatrices same e).natural.app K s x j =
      e.hom.val.app K s x (Fin.cast (congrFun same.symm s) j) := by
  have recovery := congrArg (fun H : NaturalLinearStateFamily R id A.1 A.1 => H.app K s x j)
    (isoAtRank same e).toNaturalLinearStateIso.toBasisFamily_natural
  refine recovery.trans ?_
  rcases A with ⟨m, A⟩
  rcases B with ⟨n, B⟩
  cases same
  rfl

/-- The same original rank equality normalizes the inverse family; its
full inverse matrix is retained, not chosen from a determinant witness. -/
theorem isoAtRankMatrices_inv {A B : NaturalModels R T} (same : B.1 = A.1) (e : A ≅ B)
    (K : Type u) [CommRing K] [Algebra R K] (s : T.signature.SortType)
    (x : Fin (A.1 s) → K) :
    (isoAtRankMatrices same e)⁻¹.natural.app K s x = (isoAtRank same e).inv.app K s x :=
  congrArg (fun H : NaturalLinearStateFamily R id A.1 A.1 => H.app K s x)
    (isoAtRank same e).toNaturalLinearStateIso.toBasisFamily_inv_natural

variable {X Y : TotalCategory (polynomialTotalSemantics R)}

/-- A comparison at any quotient theory isomorphism, with its original
prescribed rank equality, yields the complete shared endpoint GL family.
Every incident diagram edge must use this same family at that vertex. -/
def polynomialEndpointMatrices
    (a : TotalEndpointIso (polynomialTotalSemantics R) X Y)
    (rankEq : (((polynomialTotalSemantics R).map a.theoryIso.hom.op.toLoc).toFunctor.obj
      Y.fiber).1 = X.fiber.1) : PolynomialBasisFamily R X.fiber.1 :=
  isoAtRankMatrices rankEq a.stateIso

end SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

open CategoryTheory PolynomialRealizations SemanticChanges DeclarationContext

variable {R : Type u} [CommRing R] {Q : PrimitivePresentation.{u}}
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  {U V : DeclarationContext Q} (inside : U ≤ V)
  {rank : (Selected.signature V).SortType → ℕ}
  {A B : NaturalModel R (Selected.theory V) rank}

/-- The model part of the owning context-functor equality, extracted without
changing the original rank or the actual independent natural operations. -/
theorem contextRestrictionFunctor_model (A : NaturalModel R (Selected.theory V) rank) :
    A.interpretationPullback (SetTheory.contextInterpretation inside) = A.contextRestrict inside := by
  have same := ContextFamilies.contextRestrictionFunctor_obj inside
    (⟨rank, A⟩ : NaturalModels R (Selected.theory V))
  exact eq_of_heq (Sigma.mk.inj same).2

/-- Restrict every independent whole natural-model comparison through the
actual all-Hom context functor. Both original inverse families are retained. -/
def contextNativeIso (a : NaturalLinearModelIso A B) :
    NaturalLinearModelIso (A.contextRestrict inside) (B.contextRestrict inside) :=
  naturalModelCategoryIsoInverse
    ((eqToIso (congrArg (fun E : NaturalModel R (Selected.theory U)
          (rank ∘ (Selected.namesOfLE inside).onSort) =>
          (⟨rank ∘ (Selected.namesOfLE inside).onSort, E⟩ : NaturalModels R (Selected.theory U)))
        (contextRestrictionFunctor_model inside A))).symm ≪≫
      (ContextFamilies.contextRestrictionFunctor inside).mapIso (naturalModelCategoryIso a) ≪≫
      eqToIso (congrArg (fun E : NaturalModel R (Selected.theory U)
          (rank ∘ (Selected.namesOfLE inside).onSort) =>
          (⟨rank ∘ (Selected.namesOfLE inside).onSort, E⟩ : NaturalModels R (Selected.theory U)))
        (contextRestrictionFunctor_model inside B)))

/-- Every retained component of every comparison is the same original
all-algebra map at the retained sort, including its full GL freedom. -/
theorem contextNativeIso_hom (a : NaturalLinearModelIso A B)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName U)
    (x : Fin (rank ((Selected.namesOfLE inside).onSort s)) → K) :
    (contextNativeIso inside a).hom.app K s x =
      a.hom.app K ((Selected.namesOfLE inside).onSort s) x := by
  simp only [contextNativeIso, naturalModelCategoryIsoInverse, Iso.trans_hom, Iso.symm_hom,
    eqToIso.hom, eqToIso.inv, Functor.mapIso_hom,
    NaturalModels.comp_apply, NaturalModels.eqToHom_apply, cast_eq,
    ContextFamilies.contextRestrictionFunctor_map_apply]
  rfl

/-- The inverse of the same whole comparison also keeps every original
retained component; it is obtained by the same actual context functor. -/
theorem contextNativeIso_inv (a : NaturalLinearModelIso A B)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName U)
    (x : Fin (rank ((Selected.namesOfLE inside).onSort s)) → K) :
    (contextNativeIso inside a).inv.app K s x =
      a.inv.app K ((Selected.namesOfLE inside).onSort s) x := by
  simp only [contextNativeIso, naturalModelCategoryIsoInverse, Iso.trans_inv, Iso.symm_inv,
    eqToIso.hom, eqToIso.inv, Functor.mapIso_inv,
    NaturalModels.comp_apply, NaturalModels.eqToHom_apply, cast_eq,
    ContextFamilies.contextRestrictionFunctor_map_apply]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

open CategoryTheory PolynomialRealizations SemanticChanges

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The owning polynomial family's strong coefficient transformation acts on
the actual total category. Its functor laws already contain the native χ/κ
compatibility, including all quotient theory arrows and all natural linear
maps. The exact state is the generic
`Pseudofunctor.CoGrothendieck.map` field: coefficient-change of the original
state followed by the owning family's original interchange χ. The native
object component is `NaturalModels.coefficientChange`, whose original model
readout is `NaturalModels.coefficientChange_obj`. -/
def polynomialTotalCoefficientFunctor (b : CommRingCat.of R ⟶ CommRingCat.of S) :
    TotalCategory (polynomialTotalSemantics R) ⥤ TotalCategory (polynomialTotalSemantics S) :=
  Pseudofunctor.CoGrothendieck.map
    (F := polynomialTotalSemantics R) (G := polynomialTotalSemantics S)
    (polynomialCoefficientFamily.map b.toLoc)

/-- An original full mixed arrow comparison is transported by that same
actual total functor and recovered through E22's inverse equivalence. This
acts on all comparisons, retaining the native χ/κ coherences already proved.
The complete α/β state readouts are the original generic
`TotalComparison.ofArrowIso_sourceStateHom` and
`TotalComparison.ofArrowIso_targetStateHom` on this actual functor image. -/
def polynomialComparison_baseChange (b : CommRingCat.of R ⟶ CommRingCat.of S)
    {A B C D : TotalCategory (polynomialTotalSemantics R)} {h : A ⟶ B} {h' : C ⟶ D}
    (c : TotalComparison (polynomialTotalSemantics R) h h') :
    TotalComparison (polynomialTotalSemantics S)
      ((polynomialTotalCoefficientFunctor b).map h) ((polynomialTotalCoefficientFunctor b).map h') :=
  (totalComparisonArrowIsoEquiv (polynomialTotalSemantics S) _ _).symm
    ((polynomialTotalCoefficientFunctor b).mapArrow.mapIso
      (totalComparisonArrowIsoEquiv (polynomialTotalSemantics R) h h' c))

end SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

open CategoryTheory Opposite PolynomialRealizations SemanticChanges DeclarationContext

universe j h

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  (R : Type u) [CommRing R]

/-- The native polynomial theory row at an original admissible context family.
Every representative and its actual proof-tree support comes from the owning
chosen-context construction. -/
abbrev chosenPolynomialSemantics (C : D.ClosedContextFamily) : TheorySemantics J :=
  ((ContextFamilies.chosenContextRows D R).row (op C)).toPseudoFunctor'

/-- Supported context restriction acts on all theory-changing natural-model
arrows by the actual strong transformation. Its native square retains κ and χ.
`ContextFamilies.chosenContextFamily_change` identifies the whole object
component with the original native context functor. The generic
`Pseudofunctor.CoGrothendieck.map` state field restricts the original state
and then uses the actual chosen-context/theory interchange χ. -/
def chosenContextTotalFunctor {C E : D.ClosedContextFamily} (inside : C ≤ E) :
    TotalCategory (chosenPolynomialSemantics D R E) ⥤
      TotalCategory (chosenPolynomialSemantics D R C) :=
  Pseudofunctor.CoGrothendieck.map
    (F := chosenPolynomialSemantics D R E) (G := chosenPolynomialSemantics D R C)
    ((ContextFamilies.chosenContextFamily D R).map (homOfLE inside).op.toLoc)

/-- All mixed comparisons are transported through the same native supported
context functor and classified by the established E22 equivalence.
The endpoint α/β readouts are exactly the generic
`TotalComparison.ofArrowIso_sourceStateHom` and
`TotalComparison.ofArrowIso_targetStateHom`; the same original vertex image
is shared by every incident edge. -/
def chosenComparison_contextRestrict {C E : D.ClosedContextFamily} (inside : C ≤ E)
    {A B F G : TotalCategory (chosenPolynomialSemantics D R E)} {f : A ⟶ B} {g : F ⟶ G}
    (c : TotalComparison (chosenPolynomialSemantics D R E) f g) :
    TotalComparison (chosenPolynomialSemantics D R C)
      ((chosenContextTotalFunctor D R inside).map f) ((chosenContextTotalFunctor D R inside).map g) :=
  (totalComparisonArrowIsoEquiv (chosenPolynomialSemantics D R C) _ _).symm
    ((chosenContextTotalFunctor D R inside).mapArrow.mapIso c.toArrowIso)

end SHIGURE.ConstrainedChanges.PolynomialTotalTerminals
