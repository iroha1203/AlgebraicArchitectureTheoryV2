import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramCoefficientTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialExpressionTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonTransport

/-! # Whole GL comparisons and actual arithmetic-rule coefficient transport

The coefficient action is the original entrywise action on every shared GL
and every arithmetic constant. All native primitive, edge, fixed and parameter
conditions are preserved on every new coefficient algebra. The vertex rule
action delegates to the completed arithmetic map, retaining every domain.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges

open CategoryTheory MvPolynomial PolynomialRealizations PolynomialExpressionRules
  SemanticChanges.CompletionCandidates

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] {P : PolynomialDiagramSpec k}

namespace WholeDiagramMatrixComparison

/-- The full original vertex GL carrier is transported entry by entry,
including its inverse; all simultaneous equations are derived on new algebras. -/
def mapCoefficients {c d : CandidateDiagram P R}
    (a : WholeDiagramMatrixComparison c.toSemantic d.toSemantic) (f : R →ₐ[k] S) :
    WholeDiagramMatrixComparison (c.mapCoefficients f).toSemantic (d.mapCoefficients f).toSemantic where
  matrices v := PolynomialBasisFamily.mapRing f.toRingHom (a.matrices v)
  shared_source e s hs := by
    change Matrix.GeneralLinearGroup.map f.toRingHom (a.matrices e.1 s) = 1
    rw [a.shared_source e s hs, map_one]
  shared_target e s hs := by
    change Matrix.GeneralLinearGroup.map f.toRingHom
      (a.matrices e.2.1 ((P.interpretation e).onSort s)) = 1
    rw [a.shared_target e s hs, map_one]
  total_comm v U _ _ op xs := by
    letI : Algebra R U := Algebra.compHom U f.toRingHom
    change (PolynomialBasisFamily.mapRing f.toRingHom (a.matrices v)).natural.app U _
      ((((c.mapCoefficients f).model v).evaluate U).obj.total op xs) =
        (((d.mapCoefficients f).model v).evaluate U).obj.total op
          (xs.map ((PolynomialBasisFamily.mapRing f.toRingHom (a.matrices v)).natural.app U))
    rw [PolynomialBasisFamily.mapRing_natural,
      c.mapCoefficients_model f v, d.mapCoefficients_model f v]
    exact a.total_comm v U op xs
  quantity_comm v U _ _ q xs := by
    letI : Algebra R U := Algebra.compHom U f.toRingHom
    change (PolynomialBasisFamily.mapRing f.toRingHom (a.matrices v)).natural.app U _
      ((((c.mapCoefficients f).model v).evaluate U).obj.quantity q xs) =
        (((d.mapCoefficients f).model v).evaluate U).obj.quantity q
          (xs.map ((PolynomialBasisFamily.mapRing f.toRingHom (a.matrices v)).natural.app U))
    rw [PolynomialBasisFamily.mapRing_natural,
      c.mapCoefficients_model f v, d.mapCoefficients_model f v]
    exact a.quantity_comm v U q xs
  fixed i U _ _ s x := by
    letI : Algebra R U := Algebra.compHom U f.toRingHom
    rw [PolynomialBasisFamily.mapRing_natural]
    exact a.fixed i U s x
  square e U _ _ s x := by
    letI : Algebra R U := Algebra.compHom U f.toRingHom
    change ((d.mapCoefficients f).change e).val.app U s
      ((PolynomialBasisFamily.mapRing f.toRingHom (a.matrices e.1)).natural.app U s x) =
      (PolynomialBasisFamily.mapRing f.toRingHom (a.matrices e.2.1)).natural.app U _
        (((c.mapCoefficients f).change e).val.app U s x)
    rw [c.mapCoefficients_edge f e, d.mapCoefficients_edge f e,
      PolynomialBasisFamily.mapRing_natural, PolynomialBasisFamily.mapRing_natural]
    exact a.square e U s x
  parameter p U _ _ := by
    letI : Algebra R U := Algebra.compHom U f.toRingHom
    rw [PolynomialBasisFamily.mapRing_natural]
    exact a.parameter p U

/-- Every identity comparison has precisely the full identity GL family. -/
theorem refl_matrices (D : SemanticDiagram P R) : (refl D).matrices = 1 := by
  funext v s
  apply Units.ext
  exact congrFun identityLinearStateFamily_matrices s

/-- The whole GL coefficient action preserves all original identities. -/
theorem mapCoefficients_refl (c : CandidateDiagram P R) (f : R →ₐ[k] S) :
    (refl c.toSemantic).mapCoefficients f = refl (c.mapCoefficients f).toSemantic := by
  apply ext
  funext v
  change PolynomialBasisFamily.mapRing f.toRingHom ((refl c.toSemantic).matrices v) = _
  rw [refl_matrices, refl_matrices]
  exact map_one _

/-- Every whole comparison product is transported in the same actual matrix order. -/
theorem mapCoefficients_trans {c d e : CandidateDiagram P R}
    (a : WholeDiagramMatrixComparison c.toSemantic d.toSemantic)
    (b : WholeDiagramMatrixComparison d.toSemantic e.toSemantic) (f : R →ₐ[k] S) :
    (a.trans b).mapCoefficients f = (a.mapCoefficients f).trans (b.mapCoefficients f) := by
  apply ext
  funext v
  change PolynomialBasisFamily.mapRing f.toRingHom ((a.trans b).matrices v) = _
  rw [trans_matrices, trans_matrices]
  exact map_mul _ _ _

end WholeDiagramMatrixComparison

/-- Coefficient transport on the actual whole candidate groupoid; its Hom
map acts on all original shared GL comparisons, including nontrivial ones. -/
def candidateDiagramCoefficientFunctor (f : R →ₐ[k] S) :
    CandidateDiagram P R ⥤ CandidateDiagram P S where
  obj c := c.mapCoefficients f
  map a := a.mapCoefficients f
  map_id c := WholeDiagramMatrixComparison.mapCoefficients_refl c f
  map_comp a b := WholeDiagramMatrixComparison.mapCoefficients_trans a b f

/-- Full dependent vertex input readout commutes with the original
polynomial coefficient map at every primitive output position. -/
theorem coefficientStructureInputEquiv_map {sig : Signature.{u}} {rank : sig.SortType → ℕ}
    [Finite sig.Total] [Finite sig.Quantity]
    (C : CoefficientStructure R sig rank) (f : R →+* S) :
    coefficientStructureInputEquiv S (C.map f) =
      fun j => MvPolynomial.map f (coefficientStructureInputEquiv R C j) := by
  have slot_map (slot : PrimitiveOutputSlot sig rank) :
      coefficientStructureSlotEquiv S (C.map f) slot =
        MvPolynomial.map f (coefficientStructureSlotEquiv R C slot) := by
    rcases slot with ⟨op, i⟩ | ⟨q, i⟩ <;> rfl
  funext j
  exact slot_map ((primitiveOutputSlotEnumeration (sig := sig) (rank := rank)).symm j)

/-- Finite primitive-record assembly intertwines the map on every full
polynomial input with the original complete coefficient-structure action. -/
theorem coefficientStructureAssembly_map {sig : Signature.{u}} {rank : sig.SortType → ℕ}
    [Finite sig.Total] [Finite sig.Quantity]
    (x : (j : Fin (Nat.card (PrimitiveOutputSlot sig rank))) →
      MvPolynomial ((primitiveOutputSlotEnumeration (sig := sig) (rank := rank)).symm j
        |>.variables sig rank) R) (f : R →+* S) :
    (coefficientStructureInputEquiv S).symm (fun j => MvPolynomial.map f (x j)) =
      ((coefficientStructureInputEquiv R).symm x).map f := by
  apply (coefficientStructureInputEquiv S).injective
  rw [Equiv.apply_symm_apply, coefficientStructureInputEquiv_map, Equiv.apply_symm_apply]

/-- Full polynomial/record coefficient action on the existing vertex grammar. -/
def primitiveRecordCoefficientData {sig : Signature.{u}} {rank : sig.SortType → ℕ}
    (f : R →+* S) : (t : Option (PrimitiveOutputSlot sig rank)) →
      primitiveRecordData (sig := sig) (rank := rank) R t →
        primitiveRecordData (sig := sig) (rank := rank) S t
  | some _, p => MvPolynomial.map f p
  | none, C => C.map f

/-- Actual coefficient RuleMap on every original primitive-record rule;
all arithmetic and final degree/Law domains are preserved. -/
def primitiveRecordCoefficientRuleMap {sig : Signature.{u}} {rank : sig.SortType → ℕ}
    [Finite sig.Total] [Finite sig.Quantity] [IsEmpty sig.Rel] [IsEmpty sig.Partial]
    {L : Type u} (degree : PrimitiveDegreeBounds sig)
    (equations : L → ActualPolynomialEquation sig) (f : R →+* S) :
    RuleMap (primitiveRecordRules (sig := sig) (rank := rank) R degree equations)
      (primitiveRecordRules (sig := sig) (rank := rank) S degree equations) where
  onData := primitiveRecordCoefficientData f
  onParameter
    | .arithmetic slot a, p => (coefficientRuleMap (I := slot.variables sig rank) f).onParameter a p
    | .assemble, p => p
  domain_mem r x := by
    cases r with
    | arithmetic slot a => exact Set.mem_univ _
    | assemble =>
      change ((coefficientStructureInputEquiv S).symm
          (fun j => MvPolynomial.map f (x.val.2 j))).HasDegreeBounds degree ∧
        ∀ l j ν, coeff ν ((equations l).residual
          ((coefficientStructureInputEquiv S).symm
            (fun j => MvPolynomial.map f (x.val.2 j))).toNatural j) = 0
      rw [coefficientStructureAssembly_map]
      constructor
      · exact CoefficientStructure.HasDegreeBounds.map degree x.property.1 f
      · rw [CoefficientStructure.toNatural_map]
        intro l
        exact (equations l).coefficients_zero_baseChange _ f (x.property.2 l)
  interpret_comm r x := by
    cases r with
    | arithmetic slot a =>
      exact (coefficientRuleMap (I := slot.variables sig rank) f).interpret_comm a
        ⟨(x.val.1, fun j => x.val.2 j), Set.mem_univ _⟩
    | assemble => exact (coefficientStructureAssembly_map x.val.2 f).symm

/-- The legacy same-shape RuleMap embeds as a genuine target-tree
substitution. Heterogeneous substitutions retain their distinct API. -/
def RuleMap.toExpressionSubstitution {A : RuleShape.{u}}
    {X Y : RuleData A} (F : RuleMap X Y) : RuleExpressionSubstitution X Y where
  onType := id
  rule r p := OpenRuleExpr.app (R := Y) r (F.onParameter r p) (fun j => .var j)

/-- The same-shape adapter is sound from the original primitive domain
and interpretation equations, with whole-expression soundness derived later. -/
theorem RuleMap.toExpressionSubstitution_sound {A : RuleShape.{u}}
    {X Y : RuleData A} (F : RuleMap X Y) :
    RuleExpressionSubstitutionSound F.toExpressionSubstitution F.onData := by
  intro r p values defined
  have evaluated := OpenRuleEvaluates.app (R := Y) r (F.onParameter r p)
    (fun j => .var j) (fun j => F.onData _ (values j))
      (fun j => OpenRuleEvaluates.var j) (F.domain_mem r ⟨(p, values), defined⟩)
  rw [← F.interpret_comm r ⟨(p, values), defined⟩] at evaluated
  exact evaluated

/-- Entrywise coefficient action at every original whole-assembly position. -/
def diagramCoefficientInputs (f : R →ₐ[k] S)
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s)) :
    (s : DiagramAssemblySlot P) → diagramRuleData P S (diagramAssemblyType P s)
  | .inl v => (x (.inl v)).map f.toRingHom
  | .inr s => f (x (.inr s))

/-- Full vertex, matrix and parameter readout commutes with the actual
coefficient map, before any domain predicate is imposed. -/
theorem diagramAssemblyRaw_coefficientInputs (f : R →ₐ[k] S)
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s)) :
    diagramAssemblyRaw P (diagramCoefficientInputs f x) =
      (diagramAssemblyRaw P x).mapCoefficients f := by
  apply PolynomialDiagramSpec.RawData.ext
  · funext v i
    rcases i with ⟨op, j, ν⟩ | ⟨q, j, ν⟩
    · exact coeff_map f.toRingHom _ ν.val
    · exact coeff_map f.toRingHom _ ν.val
  · rfl
  · rfl

/-- The unit-inverse scalar is sent by exactly the same original ring map. -/
theorem diagramAssemblyInverse_coefficientInputs (f : R →ₐ[k] S)
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s)) :
    diagramAssemblyInverse P (diagramCoefficientInputs f x) =
      fun i => f (diagramAssemblyInverse P x i) := rfl

/-- Every original final-domain condition transports from the completed
actual polynomial coefficient theorems, including all inverse-unit equations. -/
theorem diagramAssemblyDefined_coefficientInputs (f : R →ₐ[k] S)
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s))
    (h : DiagramAssemblyDefined P x) :
    DiagramAssemblyDefined P (diagramCoefficientInputs f x) where
  bounds v := CoefficientStructure.HasDegreeBounds.map (P.degree v) (h.bounds v) f.toRingHom
  laws := by
    rw [diagramAssemblyRaw_coefficientInputs]
    exact ((diagramAssemblyCandidate P x h).mapCoefficients f).laws
  total := by
    rw [diagramAssemblyRaw_coefficientInputs]
    exact ((diagramAssemblyCandidate P x h).mapCoefficients f).total
  quantity := by
    rw [diagramAssemblyRaw_coefficientInputs]
    exact ((diagramAssemblyCandidate P x h).mapCoefficients f).quantity
  shared := by
    rw [diagramAssemblyRaw_coefficientInputs]
    exact ((diagramAssemblyCandidate P x h).mapCoefficients f).shared
  relations := by
    rw [diagramAssemblyRaw_coefficientInputs]
    exact ((diagramAssemblyCandidate P x h).mapCoefficients f).relations
  fixed := by
    rw [diagramAssemblyRaw_coefficientInputs]
    exact ((diagramAssemblyCandidate P x h).mapCoefficients f).fixed
  equations := by
    rw [diagramAssemblyRaw_coefficientInputs]
    exact ((diagramAssemblyCandidate P x h).mapCoefficients f).equations
  unitEquation := by
    rw [diagramAssemblyRaw_coefficientInputs, diagramAssemblyInverse_coefficientInputs]
    exact ((diagramAssemblyCandidate P x h).mapCoefficients f).unitEquation

/-- The original whole rule-data action maps each existing intermediate
full polynomial/record or scalar and maps the actual final candidate. -/
def wholeDiagramCoefficientData (f : R →ₐ[k] S) : (t : DiagramRuleType P) →
    diagramRuleData P R t → diagramRuleData P S t
  | some (.inl ⟨_, t⟩), x => primitiveRecordCoefficientData f.toRingHom t x
  | some (.inr _), x => f x
  | none, x => x.mapCoefficients f

/-- The original finite input enumeration commutes with coefficient change
without altering any dependent vertex or matrix coordinate. -/
theorem diagramAssemblyInputsEquiv_coefficientInputs (f : R →ₐ[k] S)
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s)) :
    diagramAssemblyInputsEquiv P S (diagramCoefficientInputs f x) =
      fun j => wholeDiagramCoefficientData f _ (diagramAssemblyInputsEquiv P R x j) := by
  have slot_map (slot : DiagramAssemblySlot P) :
      diagramCoefficientInputs f x slot =
        wholeDiagramCoefficientData f (diagramAssemblyType P slot) (x slot) := by
    cases slot <;> rfl
  funext j
  exact slot_map ((diagramAssemblyEnumeration P).symm j)

/-- Actual same-shape Hpoly coefficient RuleMap, retaining all original
arithmetic constructors, typed matrix positions and final-domain equations. -/
def wholeDiagramCoefficientRuleMap (f : R →ₐ[k] S) :
    RuleMap (wholeDiagramRules P R) (wholeDiagramRules P S) where
  onData := wholeDiagramCoefficientData f
  onParameter
    | .vertex v r, p =>
      (primitiveRecordCoefficientRuleMap (P.degree v) (P.equation v) f.toRingHom).onParameter r p
    | .scalar, a => f a
    | .assemble, p => p
  domain_mem r x := by
    cases r with
    | vertex v r =>
      exact (primitiveRecordCoefficientRuleMap (P.degree v) (P.equation v)
        f.toRingHom).domain_mem r ⟨(x.val.1, fun j => x.val.2 j), x.property⟩
    | scalar => exact Set.mem_univ _
    | assemble =>
      have tuple : (diagramAssemblyInputsEquiv P S).symm
          (fun j => wholeDiagramCoefficientData f _ (x.val.2 j)) =
          diagramCoefficientInputs f ((diagramAssemblyInputsEquiv P R).symm x.val.2) := by
        apply (diagramAssemblyInputsEquiv P S).injective
        rw [Equiv.apply_symm_apply, diagramAssemblyInputsEquiv_coefficientInputs,
          Equiv.apply_symm_apply]
      change DiagramAssemblyDefined P ((diagramAssemblyInputsEquiv P S).symm
        (fun j => wholeDiagramCoefficientData f
          (diagramAssemblyType P ((diagramAssemblyEnumeration P).symm j)) (x.val.2 j)))
      rw [tuple]
      exact diagramAssemblyDefined_coefficientInputs f _ x.property
  interpret_comm r x := by
    cases r with
    | vertex v r =>
      exact (primitiveRecordCoefficientRuleMap (P.degree v) (P.equation v)
        f.toRingHom).interpret_comm r ⟨(x.val.1, fun j => x.val.2 j), x.property⟩
    | scalar => rfl
    | assemble =>
      apply CandidateDiagram.eq_of_data_inverse_eq (P := P) (R := S)
      · change (diagramAssemblyRaw P ((diagramAssemblyInputsEquiv P R).symm x.val.2)).mapCoefficients f =
          diagramAssemblyRaw P ((diagramAssemblyInputsEquiv P S).symm
            (fun j => wholeDiagramCoefficientData f
              (diagramAssemblyType P ((diagramAssemblyEnumeration P).symm j)) (x.val.2 j)))
        rw [← diagramAssemblyRaw_coefficientInputs]
        congr 1
        apply (diagramAssemblyInputsEquiv P S).injective
        rw [diagramAssemblyInputsEquiv_coefficientInputs, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
      · change (fun i => f (diagramAssemblyInverse P
          ((diagramAssemblyInputsEquiv P R).symm x.val.2) i)) =
          diagramAssemblyInverse P ((diagramAssemblyInputsEquiv P S).symm
            (fun j => wholeDiagramCoefficientData f
              (diagramAssemblyType P ((diagramAssemblyEnumeration P).symm j)) (x.val.2 j)))
        rw [← diagramAssemblyInverse_coefficientInputs]
        congr 1
        apply (diagramAssemblyInputsEquiv P S).injective
        rw [diagramAssemblyInputsEquiv_coefficientInputs, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]

/-- Whole arithmetic candidate evaluation commutes with the original
coordinate coefficient action, by induction over the actual syntax. -/
theorem wholeDiagramCoefficientRuleMap_candidate (f : R →ₐ[k] S)
    (e : RuleCandidate (wholeDiagramRules P R) none) :
    ((wholeDiagramCoefficientRuleMap (P := P) f).candidate e).eval = e.eval.mapCoefficients f :=
  (wholeDiagramCoefficientRuleMap (P := P) f).eval_candidate e

/-- The record functor and actual primitive-rule map have the identical
original coefficient action at every complete candidate object. -/
theorem wholeDiagramCoefficientFunctor_objects (f : R →ₐ[k] S)
    (c : CandidateDiagram P R) :
    (candidateDiagramCoefficientFunctor (P := P) f).obj c =
      (wholeDiagramCoefficientRuleMap (P := P) f).onData none c := rfl

/-- Every original comparison generator is transported by the full GL
functor, with the recursively evaluated endpoints explicitly identified. -/
def wholeDiagramCoefficientGeneratorMap (f : R →ₐ[k] S) :
    RuleComparisonMap (wholeDiagramCoefficientRuleMap (P := P) f)
      (RuleComparisonGraph.recordArrows (wholeDiagramRules P R))
      (RuleComparisonGraph.recordArrows (wholeDiagramRules P S)) where
  onGenerator {x y} a :=
    eqToHom ((wholeDiagramCoefficientRuleMap (P := P) f).eval_candidate x) ≫
      (candidateDiagramCoefficientFunctor (P := P) f).map a ≫
        eqToHom ((wholeDiagramCoefficientRuleMap (P := P) f).eval_candidate y).symm

/-- Endpoint equalities do not change the original comparison meaning. -/
private theorem diagram_comparison_endpoint_square {C : Type*} [Category C]
    {x y x' y' : C} (p : x' = x) (q : y' = y) (a : x ⟶ y) :
    a ≫ eqToHom q.symm =
      eqToHom p.symm ≫ (eqToHom p ≫ a ≫ eqToHom q.symm) := by
  cases p
  cases q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Generator soundness comes from the actual whole GL action; relation
preservation and all-word naturality remain derived results. -/
theorem wholeDiagramCoefficientGeneratorMap_sound (f : R →ₐ[k] S) :
    GeneratorTransportSound (wholeDiagramCoefficientGeneratorMap (P := P) f)
      (candidateDiagramCoefficientFunctor (P := P) f) (wholeDiagramCoefficientFunctor_objects (P := P) f) := by
  intro x y a
  change (candidateDiagramCoefficientFunctor (P := P) f).map a ≫
      eqToHom ((wholeDiagramCoefficientRuleMap (P := P) f).eval_candidate y).symm =
    eqToHom ((wholeDiagramCoefficientRuleMap (P := P) f).eval_candidate x).symm ≫
      (eqToHom ((wholeDiagramCoefficientRuleMap (P := P) f).eval_candidate x) ≫
        (candidateDiagramCoefficientFunctor (P := P) f).map a ≫
          eqToHom ((wholeDiagramCoefficientRuleMap (P := P) f).eval_candidate y).symm)
  exact diagram_comparison_endpoint_square (C := CandidateDiagram P S)
    ((wholeDiagramCoefficientRuleMap (P := P) f).eval_candidate x)
    ((wholeDiagramCoefficientRuleMap (P := P) f).eval_candidate y)
    ((candidateDiagramCoefficientFunctor (P := P) f).map a)

/-- Actual coefficient transport of generated whole comparison words,
using the derived preservation of the id/product/inverse relations. -/
def wholeDiagramSyntaxCoefficientTransport (f : R →ₐ[k] S) :
    SyntaxGroupoid (wholeDiagramPresentation P (R := R)) ⥤
      SyntaxGroupoid (wholeDiagramPresentation P (R := S)) :=
  recordComparisonSyntaxTransport (wholeDiagramCoefficientRuleMap (P := P) f)
    (wholeDiagramCoefficientGeneratorMap (P := P) f) (candidateDiagramCoefficientFunctor (P := P) f)
      (wholeDiagramCoefficientFunctor_objects (P := P) f) (wholeDiagramCoefficientGeneratorMap_sound (P := P) f)

/-- The original evaluation square commutes on every comparison word,
with components generated from recursive candidate evaluation. -/
def wholeDiagramCoefficientEvaluationIso (f : R →ₐ[k] S) :
    wholeDiagramNormalFormFunctor P ⋙ candidateDiagramCoefficientFunctor (P := P) f ≅
      wholeDiagramSyntaxCoefficientTransport (P := P) f ⋙ wholeDiagramNormalFormFunctor P :=
  NatIso.ofComponents
    (fun x => eqToIso ((wholeDiagramCoefficientFunctor_objects (P := P) f x.as.as.candidate.eval).trans
      ((wholeDiagramCoefficientRuleMap (P := P) f).eval_candidate x.as.as.candidate).symm))
    (by
      rintro ⟨x⟩ ⟨y⟩ a
      refine Quot.inductionOn a ?_
      intro word
      exact freeEvaluation_transport (wholeDiagramCoefficientGeneratorMap (P := P) f)
        (candidateDiagramCoefficientFunctor (P := P) f) (wholeDiagramCoefficientFunctor_objects (P := P) f)
          (wholeDiagramCoefficientGeneratorMap_sound (P := P) f) word)

omit [Algebra k S] in
/-- Every arbitrary ring map is included by the induced k-action on its
target. This adapter adds no flatness or injectivity requirement. -/
def candidateDiagramMapRing (c : CandidateDiagram P R) (f : R →+* S) :
    letI : Algebra k S := (f.comp (algebraMap k R)).toAlgebra
    CandidateDiagram P S := by
  letI : Algebra k S := (f.comp (algebraMap k R)).toAlgebra
  let φ : R →ₐ[k] S := { toRingHom := f, commutes' := fun _ => rfl }
  exact c.mapCoefficients φ

omit [Algebra k S] in
/-- The arbitrary-ring-map adapter has the same original scalar action
on every monomial coefficient; no selected subring or flat locus is used. -/
theorem candidateDiagramMapRing_coefficients (c : CandidateDiagram P R) (f : R →+* S)
    (v : P.shape.Vertex) (i : BoundedPrimitiveCoefficientIndex (P.rank v) (P.degree v)) :
    letI : Algebra k S := (f.comp (algebraMap k R)).toAlgebra
    (candidateDiagramMapRing c f).data.coefficients v i = f (c.data.coefficients v i) := rfl

/-- Transporting the actual arithmetic quote and quoting the transported
whole candidate give the same complete original coefficient normal form. -/
theorem wholeDiagramCoefficientQuote_normalForm (f : R →ₐ[k] S)
    (c : CandidateDiagram P R) :
    ((wholeDiagramCoefficientRuleMap (P := P) f).candidate (wholeDiagramQuoteCandidate P c)).eval =
      (wholeDiagramQuoteCandidate P (c.mapCoefficients f)).eval := by
  rw [wholeDiagramCoefficientRuleMap_candidate, wholeDiagramQuoteCandidate_eval,
    wholeDiagramQuoteCandidate_eval]

/-- Conjugation by literal object equalities preserves the original identity. -/
private theorem diagram_endpoint_identity {C : Type*} [Category C]
    {x x' : C} (p : x' = x) :
    eqToHom p ≫ 𝟙 x ≫ eqToHom p.symm = 𝟙 x' := by
  cases p
  simp only [eqToHom_refl, Category.comp_id]

/-- Literal endpoint transport respects original composition. -/
private theorem diagram_endpoint_composition {C : Type*} [Category C]
    {x y z x' y' z' : C} (p : x' = x) (q : y' = y) (r : z' = z)
    (a : x ⟶ y) (b : y ⟶ z) :
    eqToHom p ≫ (a ≫ b) ≫ eqToHom r.symm =
      (eqToHom p ≫ a ≫ eqToHom q.symm) ≫
        (eqToHom q ≫ b ≫ eqToHom r.symm) := by
  cases p
  cases q
  cases r
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The original object-recovery equality is natural on every native arrow. -/
private theorem diagram_endpoint_counit {C : Type*} [Category C]
    {x y x' y' : C} (p : x' = x) (q : y' = y) (a : x ⟶ y) :
    (eqToHom p ≫ a ≫ eqToHom q.symm) ≫ eqToHom q = eqToHom p ≫ a := by
  cases p
  cases q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Canonical generic extraction acts on every native comparison. Objects
are literally CAN-0's extracted records, without a choice of basis representative. -/
def semanticDiagramExtraction : SemanticDiagram P R ⥤ CandidateDiagram P R where
  obj D := D.toCandidate
  map {D E} a := WholeDiagramMatrixComparison.ofNative
    (eqToHom D.toCandidate_toSemantic ≫ a ≫ eqToHom E.toCandidate_toSemantic.symm)
  map_id D := by
    apply (wholeDiagramMatrixHomEquiv _ _).injective
    change (WholeDiagramMatrixComparison.ofNative
      (eqToHom D.toCandidate_toSemantic ≫ 𝟙 D ≫
        eqToHom D.toCandidate_toSemantic.symm)).toNative =
          (WholeDiagramMatrixComparison.refl D.toCandidate.toSemantic).toNative
    simp only [WholeDiagramMatrixComparison.refl,
      WholeDiagramMatrixComparison.toNative_ofNative]
    exact diagram_endpoint_identity (C := SemanticDiagram P R) D.toCandidate_toSemantic
  map_comp {D E F} a b := by
    apply (wholeDiagramMatrixHomEquiv _ _).injective
    change (WholeDiagramMatrixComparison.ofNative
      (eqToHom D.toCandidate_toSemantic ≫ (a ≫ b) ≫
        eqToHom F.toCandidate_toSemantic.symm)).toNative =
      ((WholeDiagramMatrixComparison.ofNative
        (eqToHom D.toCandidate_toSemantic ≫ a ≫ eqToHom E.toCandidate_toSemantic.symm)).trans
        (WholeDiagramMatrixComparison.ofNative
          (eqToHom E.toCandidate_toSemantic ≫ b ≫
            eqToHom F.toCandidate_toSemantic.symm))).toNative
    simp only [WholeDiagramMatrixComparison.trans,
      WholeDiagramMatrixComparison.toNative_ofNative]
    change eqToHom D.toCandidate_toSemantic ≫ (a ≫ b) ≫
        eqToHom F.toCandidate_toSemantic.symm =
      (eqToHom D.toCandidate_toSemantic ≫ a ≫ eqToHom E.toCandidate_toSemantic.symm) ≫
        (eqToHom E.toCandidate_toSemantic ≫ b ≫ eqToHom F.toCandidate_toSemantic.symm)
    exact diagram_endpoint_composition (C := SemanticDiagram P R)
      D.toCandidate_toSemantic E.toCandidate_toSemantic F.toCandidate_toSemantic a b

/-- Canonical extraction and evaluation recover every independent native
object and comparison by the original actual object-recovery equalities. -/
def semanticDiagramExtractionIso :
    semanticDiagramExtraction (P := P) (R := R) ⋙ candidateDiagramEvaluation ≅
      𝟭 (SemanticDiagram P R) :=
  NatIso.ofComponents (fun D => eqToIso D.toCandidate_toSemantic)
    (by
      intro D E a
      change (WholeDiagramMatrixComparison.ofNative
        (eqToHom D.toCandidate_toSemantic ≫ a ≫
          eqToHom E.toCandidate_toSemantic.symm)).toNative ≫
            eqToHom E.toCandidate_toSemantic = eqToHom D.toCandidate_toSemantic ≫ a
      rw [WholeDiagramMatrixComparison.toNative_ofNative]
      exact diagram_endpoint_counit (C := SemanticDiagram P R)
        D.toCandidate_toSemantic E.toCandidate_toSemantic a)

/-- The same canonical extraction is a natural inverse on all coefficient
candidates. Full faithfulness cancels only the already proved evaluation functor. -/
def candidateDiagramExtractionIso :
    candidateDiagramEvaluation (P := P) (R := R) ⋙ semanticDiagramExtraction ≅
      𝟭 (CandidateDiagram P R) :=
  Functor.fullyFaithfulCancelRight (candidateDiagramEvaluation (P := P) (R := R))
    ((Functor.associator _ _ _) ≪≫
      CategoryTheory.Functor.isoWhiskerLeft _ (semanticDiagramExtractionIso (P := P) (R := R)) ≪≫
        Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm)

/-- Actual coefficient change on independent native diagrams uses their
literal generic readout and the original coordinate action. -/
def semanticDiagramCoefficientFunctor (f : R →ₐ[k] S) :
    SemanticDiagram P R ⥤ SemanticDiagram P S :=
  semanticDiagramExtraction (P := P) (R := R) ⋙
    candidateDiagramCoefficientFunctor (P := P) f ⋙ candidateDiagramEvaluation

/-- Every independently supplied model is transported by its original
all-algebra scalar restriction, not by a chosen isomorphic model. -/
theorem semanticDiagramCoefficientFunctor_models (f : R →ₐ[k] S)
    (D : SemanticDiagram P R) (v : P.shape.Vertex) :
    ((semanticDiagramCoefficientFunctor (P := P) f).obj D).models v =
      (D.models v).baseChange f.toRingHom := by
  change (D.toCandidate.mapCoefficients f).model v = _
  rw [CandidateDiagram.mapCoefficients_model]
  have same := congrArg (fun E : SemanticDiagram P R => E.models v) D.toCandidate_toSemantic
  change D.toCandidate.model v = D.models v at same
  exact congrArg (fun A : NaturalModel R (P.theory v) (P.rank v) => A.baseChange f.toRingHom) same

/-- Every independent original edge family is exactly its scalar restriction. -/
theorem semanticDiagramCoefficientFunctor_edges (f : R →ₐ[k] S)
    (D : SemanticDiagram P R) (e : P.shape.Edge) :
    (((semanticDiagramCoefficientFunctor (P := P) f).obj D).edge e).val =
      (D.edge e).val.semanticBaseChange f.toRingHom := by
  change ((D.toCandidate.mapCoefficients f).change e).val = _
  rw [CandidateDiagram.mapCoefficients_edge]
  have same := congrArg (fun E : SemanticDiagram P R => (E.edge e).val) D.toCandidate_toSemantic
  change (D.toCandidate.change e).val = (D.edge e).val at same
  exact congrArg (fun H : NaturalLinearStateFamily R (P.interpretation e).onSort
    (P.rank e.1) (P.rank e.2.1) => H.semanticBaseChange f.toRingHom) same

/-- Retained native parameters have the same literal original coordinate action. -/
theorem semanticDiagramCoefficientFunctor_parameters (f : R →ₐ[k] S)
    (D : SemanticDiagram P R) (p : P.Parameter)
    (j : Fin (P.rank (P.parameterVertex p) (P.parameterSort p))) :
    ((semanticDiagramCoefficientFunctor (P := P) f).obj D).parameters p j =
      f (D.parameters p j) := rfl

/-- The inverse of every transported unit is precisely the image of the
unique original inverse, including for nonflat maps and zero rings. -/
theorem semanticDiagramCoefficientFunctor_unitInverse (f : R →ₐ[k] S)
    (D : SemanticDiagram P R) (i : P.UnitName) :
    ((semanticDiagramCoefficientFunctor (P := P) f).obj D).toCandidate.unitInverse i =
      f (D.toCandidate.unitInverse i) := by
  change (D.toCandidate.mapCoefficients f).toSemantic.toCandidate.unitInverse i = _
  rw [CandidateDiagram.toSemantic_toCandidate]
  rfl

/-- Equality transport at the original native endpoints never introduces
an additional basis matrix into the coefficient action. -/
private theorem diagram_endpoint_matrices {D E D' E' : SemanticDiagram P R}
    (p : D' = D) (q : E' = E) (a : D ⟶ E) :
    (eqToHom p ≫ a ≫ eqToHom q.symm).matrices = a.matrices := by
  cases p
  cases q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Coefficient transport of every original independent comparison is the
full entrywise action on its one shared GL per vertex. -/
theorem semanticDiagramCoefficientFunctor_map_matrices (f : R →ₐ[k] S)
    {D E : SemanticDiagram P R} (a : D ⟶ E) (v : P.shape.Vertex) :
    ((semanticDiagramCoefficientFunctor (P := P) f).map a).matrices v =
      PolynomialBasisFamily.mapRing f.toRingHom (a.matrices v) := by
  change (PolynomialBasisFamily.mapRing f.toRingHom
    ((eqToHom D.toCandidate_toSemantic ≫ a ≫
      eqToHom E.toCandidate_toSemantic.symm).matrices v)).toNaturalIso.toBasisFamily = _
  rw [PolynomialBasisFamily.toNaturalIso_toBasisFamily,
    diagram_endpoint_matrices D.toCandidate_toSemantic E.toCandidate_toSemantic a]

/-- All original forward comparison values are retained on every target
algebra under the same independent scalar-restriction structure. -/
theorem semanticDiagramCoefficientFunctor_map_hom_apply (f : R →ₐ[k] S)
    {D E : SemanticDiagram P R} (a : D ⟶ E) (v : P.shape.Vertex)
    (U : Type u) [CommRing U] [Algebra S U] (s : (P.signature v).SortType)
    (x : Fin (P.rank v s) → U) :
    letI : Algebra R U := Algebra.compHom U f.toRingHom
    (((semanticDiagramCoefficientFunctor (P := P) f).map a).vertexIso v).hom.app U s x =
      (a.vertexIso v).hom.app U s x := by
  letI : Algebra R U := Algebra.compHom U f.toRingHom
  rw [← WholeDiagramComparison.matrices_natural, semanticDiagramCoefficientFunctor_map_matrices,
    PolynomialBasisFamily.mapRing_natural]
  change (a.matrices v).natural.app U s x = (a.vertexIso v).hom.app U s x
  rw [a.matrices_natural]

/-- Both inverse native families are transported as well; coefficient
naturality retains the full independent isomorphism, not only its forward map. -/
theorem semanticDiagramCoefficientFunctor_map_inv_apply (f : R →ₐ[k] S)
    {D E : SemanticDiagram P R} (a : D ⟶ E) (v : P.shape.Vertex)
    (U : Type u) [CommRing U] [Algebra S U] (s : (P.signature v).SortType)
    (x : Fin (P.rank v s) → U) :
    letI : Algebra R U := Algebra.compHom U f.toRingHom
    (((semanticDiagramCoefficientFunctor (P := P) f).map a).vertexIso v).inv.app U s x =
      (a.vertexIso v).inv.app U s x := by
  letI : Algebra R U := Algebra.compHom U f.toRingHom
  rw [← WholeDiagramComparison.matrices_inverse_natural,
    semanticDiagramCoefficientFunctor_map_matrices,
    ← map_inv (PolynomialBasisFamily.mapRing f.toRingHom), PolynomialBasisFamily.mapRing_natural]
  change (a.matrices v)⁻¹.natural.app U s x = (a.vertexIso v).inv.app U s x
  rw [a.matrices_inverse_natural]

/-- The full syntax/independent-semantics evaluation equivalence is natural
for every original coefficient map, with no flatness hypothesis. -/
def wholeDiagramNativeCoefficientEvaluationIso (f : R →ₐ[k] S) :
    wholeDiagramEvaluation P (R := R) ⋙ semanticDiagramCoefficientFunctor (P := P) f ≅
      wholeDiagramSyntaxCoefficientTransport (P := P) f ⋙ wholeDiagramEvaluation P (R := S) := by
  let N := wholeDiagramNormalFormFunctor P (R := R)
  let E := candidateDiagramEvaluation (P := P) (R := R)
  let X := semanticDiagramExtraction (P := P) (R := R)
  let C := candidateDiagramCoefficientFunctor (P := P) f
  let E' := candidateDiagramEvaluation (P := P) (R := S)
  let T := wholeDiagramSyntaxCoefficientTransport (P := P) f
  let N' := wholeDiagramNormalFormFunctor P (R := S)
  change (N ⋙ E) ⋙ (X ⋙ C ⋙ E') ≅ T ⋙ (N' ⋙ E')
  exact Functor.associator N E (X ⋙ C ⋙ E') ≪≫
    CategoryTheory.Functor.isoWhiskerLeft N (Functor.associator E X (C ⋙ E')).symm ≪≫
      CategoryTheory.Functor.isoWhiskerLeft N (CategoryTheory.Functor.isoWhiskerRight (candidateDiagramExtractionIso (P := P) (R := R))
        (C ⋙ E')) ≪≫
      CategoryTheory.Functor.isoWhiskerLeft N (Functor.leftUnitor (C ⋙ E')) ≪≫
      (Functor.associator N C E').symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight (wholeDiagramCoefficientEvaluationIso (P := P) f) E' ≪≫
      Functor.associator T N' E'

end SHIGURE.ConstrainedChanges
