import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedComparisons

/-! # Original supported polynomial whole-diagram terminals

The original supported syntax and native comparisons are imported from their
prefix modules. This module retains the original rich supported records,
context trees, whole comparisons and coefficient terminal proofs unchanged.
-/

open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u wCtx
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {P : PrimitivePresentation.{u}} [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {R : Type u} [CommRing R] {rank : P.signature.SortType → ℕ}
  {A B : NaturalModel R P.theory rank}

/-- Each original native isomorphism restricts along the actual selected
primitive names. The original all-algebra structure maps supply preservation,
so no identity-interpretation proof tree or new preservation premise is needed. -/
def ambientSelectedIso (U : DeclarationContext P) (a : NaturalLinearModelIso A B) :
    NaturalLinearModelIso (ambientModelSelect A U) (ambientModelSelect B U) where
  hom s := a.hom s.val
  inv s := a.inv s.val
  hom_inv_id := by
    apply NaturalLinearStateFamily.ext
    intro K inst alg s x
    exact a.toNaturalLinearStateIso.inv_hom_apply K s.val x
  inv_hom_id := by
    apply NaturalLinearStateFamily.ext
    intro K inst alg s x
    exact a.toNaturalLinearStateIso.hom_inv_apply K s.val x
  total_comm K _ _ f xs := by
    let native : (ambientModelSelect A U).evaluate K ⟶ (ambientModelSelect B U).evaluate K :=
      eqToHom (ambientModelSelect_evaluate_native A U K) ≫
        ObjectProperty.homMk ((Selected.names U).restrictStructureMap (a.structureMap K)) ≫
          eqToHom (ambientModelSelect_evaluate_native B U K).symm
    have points : native.hom.onSort = (fun s : Selected.SortName U => a.hom.app K s.val) := by
      funext s x
      simp only [native, Model.comp_apply, Model.eqToHom_apply, cast_eq]
      change ((Selected.names U).restrictStructureMap (a.structureMap K)).onSort s x = _
      exact SignatureNames.restrictStructureMap_apply (Selected.names U) (a.structureMap K) s x
    have original := native.hom.total_comm f xs
    rw [points] at original
    exact original
  quantity_comm K _ _ q xs := by
    let native : (ambientModelSelect A U).evaluate K ⟶ (ambientModelSelect B U).evaluate K :=
      eqToHom (ambientModelSelect_evaluate_native A U K) ≫
        ObjectProperty.homMk ((Selected.names U).restrictStructureMap (a.structureMap K)) ≫
          eqToHom (ambientModelSelect_evaluate_native B U K).symm
    have points : native.hom.onSort = (fun s : Selected.SortName U => a.hom.app K s.val) := by
      funext s x
      simp only [native, Model.comp_apply, Model.eqToHom_apply, cast_eq]
      change ((Selected.names U).restrictStructureMap (a.structureMap K)).onSort s x = _
      exact SignatureNames.restrictStructureMap_apply (Selected.names U) (a.structureMap K) s x
    have original := native.hom.quantity_comm q xs
    rw [points] at original
    exact original

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k} {D E : SemanticDiagram P R}

/-- Canonical original Law-name tagging keeps the one independently supplied
vertex isomorphism, including both original inverse families. -/
def diagramAmbientIso (a : WholeDiagramComparison D E) (v : P.shape.Vertex) :
    NaturalLinearModelIso (diagramAmbientModel D v) (diagramAmbientModel E v) where
  toNaturalLinearStateIso := (a.vertexIso v).toNaturalLinearStateIso
  total_comm := (a.vertexIso v).total_comm
  quantity_comm := (a.vertexIso v).quantity_comm

/-- The actual equation model changes only Law typing, so the selected
original native isomorphism retains all primitive and inverse equations. -/
def diagramContextIso
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (a : WholeDiagramComparison D E) (v : P.shape.Vertex) :
    NaturalLinearModelIso (selectedEquationModel (U v) (diagramContextModel D U v))
      (selectedEquationModel (U v) (diagramContextModel E U v)) where
  toNaturalLinearStateIso := (ambientSelectedIso (U v) (diagramAmbientIso a v)).toNaturalLinearStateIso
  total_comm := (ambientSelectedIso (U v) (diagramAmbientIso a v)).total_comm
  quantity_comm := (ambientSelectedIso (U v) (diagramAmbientIso a v)).quantity_comm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctx" => diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- Every original whole native comparison restricts simultaneously. One
selected original vertex isomorphism is reused on every incident edge, both
shared endpoints, every fixed block and every retained parameter. -/
def diagramContextComparison {D E : SemanticDiagram P R} (a : WholeDiagramComparison D E) :
    WholeDiagramComparison (ctx D) (ctx E) where
  vertexIso v := diagramContextIso U a v
  shared_source e s hs K _ _ x := a.shared_source e s.val hs K x
  shared_target e s hs K _ _ x := a.shared_target e s.val hs K x
  fixed f K _ _ s x := a.fixed f K s x
  square e K _ _ s x := a.square e K s.val x
  parameter p K _ _ := a.parameter p.val K

/-- The actual context action is a functor on the original full groupoid
of native whole diagrams, retaining all simultaneous comparison arrows. -/
def diagramContextFunctor : SemanticDiagram P R ⥤ SemanticDiagram Qctx R where
  obj := ctx
  map := diagramContextComparison P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  map_id D := by
    apply WholeDiagramComparison.ext
    funext v
    apply NaturalLinearModelIso.ext <;> rfl
  map_comp a b := by
    apply WholeDiagramComparison.ext
    funext v
    apply NaturalLinearModelIso.ext <;> rfl

/-- The established candidate extraction/evaluation equivalence supplies
context transport on all original coefficient candidates and full GL arrows. -/
def candidateDiagramContextFunctor : CandidateDiagram P R ⥤ CandidateDiagram Qctx R :=
  candidateDiagramEvaluation ⋙
    diagramContextFunctor P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport ⋙
      semanticDiagramExtraction

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialExpressionRules PolynomialTermRuleTransport

variable {k R : Type u} [CommRing k] [CommRing R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))

/-- Retention of an original primitive output slot is exactly retention of
its authored total or quantity declaration, independently of its coefficients. -/
def ambientSlotKept (v : P.shape.Vertex) : PrimitiveOutputSlot (P.signature v) (P.rank v) → Prop
  | .inl ⟨f, _⟩ => Declaration.total f ∈ (U v).declarations
  | .inr ⟨q, _⟩ => Declaration.quantity q ∈ (U v).declarations

/-- Select the same primitive output coordinate with its original retained
name and exact output index. No output coefficient is truncated. -/
def ambientSlotSelect (v : P.shape.Vertex) :
    (s : PrimitiveOutputSlot (P.signature v) (P.rank v)) → ambientSlotKept P U v s →
      PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val)
  | .inl ⟨f, j⟩, h => .inl ⟨⟨f, h⟩, j⟩
  | .inr ⟨q, j⟩, h => .inr ⟨⟨q, h⟩, j⟩

/-- The retained slot's input variables are the original ordered input
coordinates under the existing named-reduct coordinate equivalence. -/
def ambientSlotVariables (v : P.shape.Vertex)
    (s : PrimitiveOutputSlot (P.signature v) (P.rank v)) (h : ambientSlotKept P U v s) :
    (ambientSlotSelect P U v s h).variables (Selected.signature (U v)) (P.rank v ∘ Subtype.val) ≃
      s.variables (P.signature v) (P.rank v) := by
  cases s with
  | inl f => exact totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f.1, h⟩
  | inr q => exact quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨q.1, h⟩

/-- Forget retention witnesses at the target assembly slot, preserving its
primitive tag and full original output index. -/
def ambientSlotLift (v : P.shape.Vertex) :
    PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val) →
      PrimitiveOutputSlot (P.signature v) (P.rank v)
  | .inl ⟨f, j⟩ => .inl ⟨f.val, j⟩
  | .inr ⟨q, j⟩ => .inr ⟨q.val, j⟩

/-- Every target assembly slot has its original retained declaration. -/
theorem ambientSlotLift_kept (v : P.shape.Vertex)
    (s : PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val)) :
    ambientSlotKept P U v (ambientSlotLift P U v s) := by
  cases s with
  | inl f => exact f.1.property
  | inr q => exact q.1.property

/-- Selecting that original slot recovers the precise target assembly slot. -/
theorem ambientSlotSelect_lift (v : P.shape.Vertex)
    (s : PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val)) :
    ambientSlotSelect P U v (ambientSlotLift P U v s) (ambientSlotLift_kept P U v s) = s := by
  cases s <;> rfl

/-- The raw context action on a vertex is the established native name
restriction followed by coefficient extraction, before degree or Law tests. -/
def ambientRecordValue (v : P.shape.Vertex)
    (C : CoefficientStructure R (P.signature v) (P.rank v)) :
    CoefficientStructure R (Selected.signature (U v)) (P.rank v ∘ Subtype.val) :=
  (C.toNatural.restrict (Selected.names (U v))).coefficients

/-- Each actual retained output polynomial is the full source polynomial
renamed by its original typed input equivalence. -/
theorem ambientRecordValue_slot (v : P.shape.Vertex)
    (C : CoefficientStructure R (P.signature v) (P.rank v))
    (s : PrimitiveOutputSlot (P.signature v) (P.rank v)) (h : ambientSlotKept P U v s) :
    coefficientStructureSlotEquiv R (ambientRecordValue P U v C) (ambientSlotSelect P U v s h) =
      MvPolynomial.rename (ambientSlotVariables P U v s h).symm
        (coefficientStructureSlotEquiv R C s) := by
  cases s with
  | inl f =>
    change (C.toNatural.restrict (Selected.names (U v))).coefficients.total ⟨f.1,h⟩ f.2 = _
    rw [NaturalStructure.coefficients_restrict_total, CoefficientStructure.coefficients_toNatural]
    rfl
  | inr q =>
    change (C.toNatural.restrict (Selected.names (U v))).coefficients.quantity ⟨q.1,h⟩ q.2 = _
    rw [NaturalStructure.coefficients_restrict_quantity, CoefficientStructure.coefficients_toNatural]
    rfl

/-- The original full degree test implies the actual target assembly's
full degree test; intermediate arithmetic remains unbounded. -/
theorem ambientRecordValue_bounded (v : P.shape.Vertex)
    (C : CoefficientStructure R (P.signature v) (P.rank v))
    (bounded : C.HasDegreeBounds (P.degree v)) :
    (ambientRecordValue P U v C).HasDegreeBounds ((P.degree v).restrict (Selected.names (U v))) := by
  have original : C.toNatural.HasDegreeBounds (P.degree v) := by
    change C.toNatural.coefficients.HasDegreeBounds (P.degree v)
    rw [CoefficientStructure.coefficients_toNatural]
    exact bounded
  exact original.restrict (Selected.names (U v))

/-- The original source assembly's Law tests construct the selected native
model using canonical Law naming and the proved native name-reduct semantics.
No finished target model or residual certificate is a supplied premise. -/
theorem ambientRecordValue_laws (v : P.shape.Vertex)
    (C : CoefficientStructure R (P.signature v) (P.rank v))
    (laws : ∀ l j ν, coeff ν ((P.equation v l).residual C.toNatural j) = 0) :
    ∀ l j ν, coeff ν ((selectedEquation (U v) l).residual (ambientRecordValue P U v C).toNatural j) = 0 := by
  let original := naturalModelOfResidualCoefficients (P.equation v) C.toNatural laws
  let named : NaturalModel R (diagramPresentation P v).theory (P.rank v) :=
    ⟨original.val, fun K _ _ l => original.property K l.val⟩
  let selected := selectedEquationModel (U v) (ambientModelSelect named (U v))
  have recovered : (ambientRecordValue P U v C).toNatural = selected.val :=
    NaturalStructure.toNatural_coefficients selected.val
  rw [recovered]
  exact (equationTheory_holds_all_iff_coeff_zero (selectedEquation (U v)) selected.val).1 selected.property

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialExpressionRules PolynomialTermRuleTransport

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxCandidate" => diagramContextCandidate P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- The actual heterogeneous whole-rule type map retains vertex records,
retained primitive slots and the existing scalar type. Omitted primitive
slots map to that scalar type with value zero; they never become root inputs. -/
def diagramContextRuleType : DiagramRuleType P → DiagramRuleType Qctx := by
  classical
  intro t
  exact match t with
    | none => none
    | some (.inr _) => some (.inr PUnit.unit)
    | some (.inl ⟨v, none⟩) => some (.inl ⟨v, none⟩)
    | some (.inl ⟨v, some s⟩) =>
      if h : ambientSlotKept P U v s then some (.inl ⟨v, some (ambientSlotSelect P U v s h)⟩)
      else some (.inr PUnit.unit)

/-- The whole-rule value action uses the already constructed context
candidate at the root, native coefficient restriction at vertex records,
full typed renaming at retained slots and identity on original scalar entries. -/
def diagramContextRuleData : (t : DiagramRuleType P) →
    diagramRuleData P R t → diagramRuleData Qctx R
      (diagramContextRuleType P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport t) := by
  classical
  intro t x
  rcases t with _ | (⟨v, _ | s⟩ | scalar)
  · exact ctxCandidate x.toSemantic
  · exact ambientRecordValue P U v x
  · by_cases h : ambientSlotKept P U v s
    · simp only [diagramContextRuleType, dif_pos h]
      exact MvPolynomial.rename (ambientSlotVariables P U v s h).symm x
    · simp only [diagramContextRuleType, dif_neg h]
      exact (0 : R)
  · exact x

/-- All target primitive assembly positions select their exact original
source placeholder; the two finite arities may be different. -/
def ambientAssemblyInput (v : P.shape.Vertex)
    (j : Fin (Nat.card (PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val)))) :
    Fin (Nat.card (PrimitiveOutputSlot (P.signature v) (P.rank v))) :=
  primitiveOutputSlotEnumeration (ambientSlotLift P U v
    ((primitiveOutputSlotEnumeration (sig := Selected.signature (U v))
      (rank := P.rank v ∘ Subtype.val)).symm j))

/-- Original whole-root scalar slots retain each actual rectangular matrix
entry, each retained parameter and each same original inverse-unit position. -/
def ambientWholeAssemblyInput : DiagramAssemblySlot Qctx → DiagramAssemblySlot P
  | .inl v => .inl v
  | .inr (.inl ⟨e,s,i,j⟩) => .inr (.inl ⟨e,s.val,i,j⟩)
  | .inr (.inr (.inl ⟨p,j⟩)) => .inr (.inr (.inl ⟨p.val,j⟩))
  | .inr (.inr (.inr i)) => .inr (.inr (.inr i))

/-- At every retained whole-root placeholder the selected source type is
the exact original target input type, including all scalar tags. -/
theorem ambientWholeAssemblyInput_type (s : DiagramAssemblySlot Qctx) :
    diagramContextRuleType P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
      (diagramAssemblyType P (ambientWholeAssemblyInput P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport s)) = diagramAssemblyType Qctx s := by
  cases s with
  | inl v => rfl
  | inr scalar => rcases scalar with ⟨e,s,i,j⟩ | (⟨p,j⟩ | i) <;> rfl

/-- Retype an actual source placeholder along its proved target type. The
open expression still reads that source position and introduces no constants. -/
private def openVariableAt {S : RuleShape.{u}} {D : RuleData.{u,u} S}
    {ι : Type wCtx} {Γ : ι → S.TypeName} (j : ι) {t : S.TypeName} (same : Γ j = t) :
    OpenRuleExpr D Γ t := same ▸ OpenRuleExpr.var j

/-- The retyped placeholder reads exactly its transported original value. -/
private theorem openVariableAt_evaluates {S : RuleShape.{u}} {D : RuleData.{u,u} S}
    {ι : Type wCtx} {Γ : ι → S.TypeName} (values : (j : ι) → D.Data (Γ j))
    (j : ι) {t : S.TypeName} (same : Γ j = t) :
    OpenRuleEvaluates values (openVariableAt j same) (cast (congrArg D.Data same) (values j)) := by
  cases same
  exact OpenRuleEvaluates.var j

/-- An actual open target whole-assembly tree obtains each input by its
original source placeholder. Different retained slot counts and scalar arities
are handled by the original finite enumerations and the proved type equality. -/
def diagramContextRootTree :
    OpenRuleExpr (wholeDiagramRules Qctx R)
      (fun j : Fin ((diagramRuleShape P).arity DiagramRule.assemble) =>
        diagramContextRuleType P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
          ((diagramRuleShape P).inputType DiagramRule.assemble j)) none :=
  OpenRuleExpr.app (R := wholeDiagramRules Qctx R) DiagramRule.assemble PUnit.unit (fun j =>
    let s := (diagramAssemblyEnumeration Qctx).symm j
    openVariableAt (D := wholeDiagramRules Qctx R)
      (Γ := fun i : Fin ((diagramRuleShape P).arity DiagramRule.assemble) =>
        diagramContextRuleType P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
          ((diagramRuleShape P).inputType DiagramRule.assemble i))
      (diagramAssemblyEnumeration P
        (ambientWholeAssemblyInput P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s))
      (by
        simpa only [diagramRuleShape, Equiv.symm_apply_apply] using
          (ambientWholeAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities
            extraSupport unitSupport s)))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxCandidate" => diagramContextCandidate P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxSemantic" => diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- The actual target root tuple reads the whole original source tuple.
This raw operation uses no root-domain proof, model or finished candidate. -/
def diagramContextRootInputs
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s)) :
    (s : DiagramAssemblySlot Qctx) → diagramRuleData Qctx R (diagramAssemblyType Qctx s)
  | .inl v => ambientRecordValue P U v (x (.inl v))
  | .inr (.inl ⟨e,s,i,j⟩) => x (.inr (.inl ⟨e,s.val,i,j⟩))
  | .inr (.inr (.inl ⟨p,j⟩)) => x (.inr (.inr (.inl ⟨p.val,j⟩)))
  | .inr (.inr (.inr i)) => x (.inr (.inr (.inr i)))

/-- Two supplied inverses of the same actual scalar coincide over any
commutative ring, including a zero ring. No rank or nontriviality is inferred. -/
private theorem inverseScalar_unique {A : Type u} [CommRing A] {a b g : A}
    (ha : a * g = 1) (hb : b * g = 1) : a = b := by
  calc
    a = a * (g * b) := by rw [mul_comm g b, hb, mul_one]
    _ = (a * g) * b := (mul_assoc a g b).symm
    _ = b := by rw [ha, one_mul]

/-- Each original inverse-unit root position is the selected candidate's
inverse of that same retained scalar. Uniqueness is used only after the full
unit polynomial readback, never after an arbitrary basis change. -/
theorem diagramContextCandidate_unitInverse (c : CandidateDiagram P R) (i : P.UnitName) :
    c.unitInverse i = (ctxCandidate c.toSemantic).unitInverse i := by
  apply inverseScalar_unique (g := aeval c.data.coordinates (P.unitValue i)) (c.unitEquation i)
  have target := (ctxCandidate c.toSemantic).unitEquation i
  have coordinates := diagramContextNaturalData_coordinates P U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport c.toSemantic
  have value : aeval (ctxSemantic c.toSemantic).toNaturalDiagramData.coordinates
      (selectedDiagramPolynomial P U trees closed (P.unitValue i) (unitSupport i)) =
      aeval c.data.coordinates (P.unitValue i) :=
    (congrArg (fun coords : selectedDiagramCoordinate P U trees closed → R =>
      aeval coords (selectedDiagramPolynomial P U trees closed (P.unitValue i) (unitSupport i))) coordinates).trans
        ((selectedDiagramPolynomial_aeval P U trees closed c.toSemantic (P.unitValue i) (unitSupport i)).trans
          (congrArg (fun coords : P.Coordinate → R => aeval coords (P.unitValue i)) c.toNaturalData_coordinates))
  exact (congrArg (fun z : R => (ctxCandidate c.toSemantic).unitInverse i * z) value).symm.trans target

/-- The target root values coincide with actual quote inputs of the context
candidate derived from the source root domain. Vertex recovery uses the
original full bound test; scalars retain their original positions and inverses. -/
theorem diagramContextRootInputs_quote
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s))
    (defined : DiagramAssemblyDefined P x) :
    diagramContextRootInputs P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x =
      diagramQuoteInputs Qctx (ctxCandidate (diagramAssemblyCandidate P x defined).toSemantic) := by
  funext s
  cases s with
  | inl v =>
    change ambientRecordValue P U v (x (.inl v)) =
      ((ctxSemantic (diagramAssemblyCandidate P x defined).toSemantic).toNaturalDiagramData.readout.vertex v).coefficients
    have readback := congrArg NaturalStructure.coefficients
      ((ctxSemantic (diagramAssemblyCandidate P x defined).toSemantic).toNaturalDiagramData.readout_recovers_vertex v)
    have vertex := congrArg (fun A : NaturalStructure R (P.signature v) (P.rank v) =>
      (A.restrict (Selected.names (U v))).coefficients)
        (diagramAssembly_recovers_full_vertex P x defined v)
    exact vertex.symm.trans readback.symm
  | inr scalar =>
    rcases scalar with ⟨e,s,i,j⟩ | (⟨p,j⟩ | i)
    · change x (.inr (.inl ⟨e,s.val,i,j⟩)) =
        ((diagramContextChange P U trees closed (diagramAssemblyCandidate P x defined).toSemantic e).val.matrices s) i j
      change x (.inr (.inl ⟨e,s.val,i,j⟩)) =
        ((diagramAssemblyCandidate P x defined).data.matrices e).toNatural.matrices s.val i j
      exact (congrArg (fun H => H s.val i j)
        (StateMatrices.matrices_toNatural ((diagramAssemblyCandidate P x defined).data.matrices e))).symm
    · rfl
    · exact diagramContextCandidate_unitInverse P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport (diagramAssemblyCandidate P x defined) i

/-- The actual source whole-root domain therefore entails every target
whole-root condition, including all paths, fixed data, extra equations and
unit inverse equations, at the raw selected placeholder tuple. -/
theorem diagramContextRootInputs_defined
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s))
    (defined : DiagramAssemblyDefined P x) :
    DiagramAssemblyDefined Qctx
      (diagramContextRootInputs P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x) := by
  rw [diagramContextRootInputs_quote P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x defined]
  exact diagramQuoteInputs_defined Qctx (ctxCandidate (diagramAssemblyCandidate P x defined).toSemantic)

/-- Actual target root assembly at the original source placeholders recovers
the same constructed context candidate, including its inverse-unit entries. -/
theorem diagramContextRootInputs_candidate
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s))
    (defined : DiagramAssemblyDefined P x) :
    diagramAssemblyCandidate Qctx
      (diagramContextRootInputs P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x)
      (diagramContextRootInputs_defined P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x defined) =
      ctxCandidate (diagramAssemblyCandidate P x defined).toSemantic := by
  apply CandidateDiagram.eq_of_data_inverse_eq
  · exact (congrArg (diagramAssemblyRaw (R := R) Qctx)
      (diagramContextRootInputs_quote P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x defined)).trans
        (diagramAssemblyRaw_quoteInputs (R := R) Qctx
          (ctxCandidate (diagramAssemblyCandidate P x defined).toSemantic))
  · exact (congrArg (diagramAssemblyInverse (R := R) Qctx)
      (diagramContextRootInputs_quote P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x defined)).trans
        (diagramAssemblyInverse_quoteInputs (R := R) Qctx
          (ctxCandidate (diagramAssemblyCandidate P x defined).toSemantic))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialExpressionRules PolynomialTermRuleTransport

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "onTypeCtx" => diagramContextRuleType P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "onDataCtx" => diagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "rootValues" => diagramContextRootInputs (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- Each retained slot's existing arithmetic substitution uses the actual
coordinate-renaming polynomial and the two already proved grammar embeddings. -/
def ambientArithmeticSubstitution (v : P.shape.Vertex)
    (s : PrimitiveOutputSlot (P.signature v) (P.rank v)) (h : ambientSlotKept P U v s) :
    RuleExpressionSubstitution (arithmeticRules R (s.variables (P.signature v) (P.rank v)))
      (wholeDiagramRules Qctx R) :=
  ((diagramVertexSubstitution (R := R) Qctx v).comp
    (primitiveSlotSubstitution (R := R) ((P.degree v).restrict (Selected.names (U v)))
      (selectedEquation (U v)) (ambientSlotSelect P U v s h))).comp
        (polynomialSubstitution (R := R) (fun i => X ((ambientSlotVariables P U v s h).symm i)))

/-- The arithmetic replacement reads every full original polynomial by
its typed input rename, using existing primitive C/X/add/mul soundness. -/
theorem ambientArithmeticSubstitution_sound (v : P.shape.Vertex)
    (s : PrimitiveOutputSlot (P.signature v) (P.rank v)) (h : ambientSlotKept P U v s) :
    RuleExpressionSubstitutionSound
      (ambientArithmeticSubstitution (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v s h)
      (fun _ p => MvPolynomial.rename (ambientSlotVariables P U v s h).symm p) := by
  have renameVariables : MvPolynomial.aeval (R := R) (fun i =>
        (X ((ambientSlotVariables P U v s h).symm i) :
          MvPolynomial ((ambientSlotSelect P U v s h).variables
            (Selected.signature (U v)) (P.rank v ∘ Subtype.val)) R)) =
      MvPolynomial.rename (ambientSlotVariables P U v s h).symm := by
    ext i
    rw [MvPolynomial.aeval_X, MvPolynomial.rename_X]
  have embedded := RuleExpressionSubstitution.comp_sound (diagramVertexSubstitution (R := R) Qctx v)
    (primitiveSlotSubstitution (R := R) ((P.degree v).restrict (Selected.names (U v)))
      (selectedEquation (U v)) (ambientSlotSelect P U v s h))
    (fun _ p => p) (fun _ p => p)
    (primitiveSlotSubstitution_sound (R := R) _ _ _) (diagramVertexSubstitution_sound (R := R) Qctx v)
  have result := RuleExpressionSubstitution.comp_sound
    ((diagramVertexSubstitution (R := R) Qctx v).comp
      (primitiveSlotSubstitution (R := R) ((P.degree v).restrict (Selected.names (U v)))
        (selectedEquation (U v)) (ambientSlotSelect P U v s h)))
    (polynomialSubstitution (R := R) (fun i => X ((ambientSlotVariables P U v s h).symm i)))
    (fun _ p => MvPolynomial.aeval (R := R) (fun i =>
        (X ((ambientSlotVariables P U v s h).symm i) :
          MvPolynomial ((ambientSlotSelect P U v s h).variables
            (Selected.signature (U v)) (P.rank v ∘ Subtype.val)) R)) p)
    (fun _ p => p) (polynomialSubstitution_sound (R := R) _) embedded
  rw [renameVariables] at result
  exact result

/-- The finite target vertex-assembly input is typed by its precise retained
original source placeholder. Target and source primitive counts are distinct. -/
theorem ambientAssemblyInput_type (v : P.shape.Vertex)
    (j : Fin (Nat.card (PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val)))) :
    onTypeCtx ((diagramRuleShape P).inputType (.vertex v .assemble) (ambientAssemblyInput P U v j)) =
      (diagramRuleShape Qctx).inputType (.vertex v .assemble) j := by
  classical
  simp only [diagramRuleShape, primitiveRecordShape, ambientAssemblyInput,
    Equiv.symm_apply_apply]
  rw [diagramContextRuleType, dif_pos (ambientSlotLift_kept P U v _), ambientSlotSelect_lift]
  rfl

/-- Actual heterogeneous target vertex assembly selects only retained
original polynomial placeholders. No record or model is a rule parameter. -/
def diagramContextVertexTree (v : P.shape.Vertex) :
    OpenRuleExpr (wholeDiagramRules Qctx R)
      (fun j : Fin ((diagramRuleShape P).arity (.vertex v .assemble)) =>
        onTypeCtx ((diagramRuleShape P).inputType (.vertex v .assemble) j))
      (onTypeCtx ((diagramRuleShape P).resultType (.vertex v .assemble))) :=
  OpenRuleExpr.app (R := wholeDiagramRules Qctx R) (DiagramRule.vertex v .assemble) PUnit.unit (fun j =>
    openVariableAt (D := wholeDiagramRules Qctx R)
      (Γ := fun i : Fin ((diagramRuleShape P).arity (.vertex v .assemble)) =>
        onTypeCtx ((diagramRuleShape P).inputType (.vertex v .assemble) i))
      (ambientAssemblyInput P U v j)
      (ambientAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v j))

/-- The full original finite grammar is translated by actual target open
trees: retained arithmetic, differently sized vertex and whole assemblies,
original scalar constants, and zero-valued discarded arithmetic slots. -/
def diagramContextSubstitution :
    RuleExpressionSubstitution (wholeDiagramRules P R) (wholeDiagramRules Qctx R) where
  onType := onTypeCtx
  rule
    | .vertex v (.arithmetic s a), p => by
      classical
      by_cases h : ambientSlotKept P U v s
      · simpa only [diagramRuleShape, primitiveRecordShape, diagramContextRuleType, dif_pos h] using
          (ambientArithmeticSubstitution (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v s h).rule a p
      · simp only [diagramRuleShape, primitiveRecordShape, diagramContextRuleType, dif_neg h]
        exact OpenRuleExpr.app (R := wholeDiagramRules Qctx R) DiagramRule.scalar (0 : R) (fun j => Fin.elim0 j)
    | .vertex v .assemble, _ =>
      diagramContextVertexTree P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v
    | .scalar, p => OpenRuleExpr.app (R := wholeDiagramRules Qctx R) DiagramRule.scalar p (fun j => Fin.elim0 j)
    | .assemble, _ =>
      diagramContextRootTree P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialExpressionRules PolynomialTermRuleTransport

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "onTypeCtx" => diagramContextRuleType P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "onDataCtx" => diagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "rootValues" => diagramContextRootInputs (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "subCtx" => diagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- Apply an enumeration's original inverse law to an entire dependent slot
action, including its result type and all proof-indexed internal arguments. -/
private theorem primitiveSlotAction_enum_heq
    {sig : Signature.{u}} {rank : sig.SortType → ℕ}
    [Finite sig.Total] [Finite sig.Quantity]
    {β : PrimitiveOutputSlot sig rank → Type u}
    (f : (s : PrimitiveOutputSlot sig rank) → β s)
    (s : PrimitiveOutputSlot sig rank) :
    HEq (f ((primitiveOutputSlotEnumeration (sig := sig) (rank := rank)).symm
      (primitiveOutputSlotEnumeration s))) (f s) :=
  congr_arg_heq f
    ((primitiveOutputSlotEnumeration (sig := sig) (rank := rank)).symm_apply_apply s)

/-- The enumerated coefficient input is heterogeneously the original full
slot polynomial. The whole dependent value is transported at once. -/
private theorem coefficientStructureInputEquiv_enum_heq
    {sig : Signature.{u}} {rank : sig.SortType → ℕ}
    [Finite sig.Total] [Finite sig.Quantity]
    {T : Type u} [CommRing T]
    (C : CoefficientStructure T sig rank) (s : PrimitiveOutputSlot sig rank) :
    HEq (coefficientStructureInputEquiv T C
      (primitiveOutputSlotEnumeration s))
      (coefficientStructureSlotEquiv T C s) := by
  change HEq
    (coefficientStructureSlotEquiv T C
      ((primitiveOutputSlotEnumeration (sig := sig) (rank := rank)).symm
        (primitiveOutputSlotEnumeration s)))
    (coefficientStructureSlotEquiv T C s)
  exact primitiveSlotAction_enum_heq (coefficientStructureSlotEquiv T C) s

/-- The target finite vertex tuple reads each retained original polynomial
from its exact source position. Both finite enumerations transport the whole
dependent data action, before its actual retained-polynomial readback. -/
private theorem ambientAssemblyInput_value (v : P.shape.Vertex)
    (C : CoefficientStructure R (P.signature v) (P.rank v))
    (j : Fin (Nat.card (PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val)))) :
    cast (congrArg (diagramRuleData Qctx R)
      (ambientAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v j))
      (onDataCtx _ ((coefficientStructureInputEquiv R C) (ambientAssemblyInput P U v j))) =
      coefficientStructureInputEquiv R (ambientRecordValue P U v C) j := by
  classical
  apply eq_of_heq
  rw [cast_heq_iff_heq]
  obtain ⟨s, rfl⟩ := (primitiveOutputSlotEnumeration
    (sig := Selected.signature (U v)) (rank := P.rank v ∘ Subtype.val)).surjective j
  let sourceEnum := primitiveOutputSlotEnumeration
    (sig := P.signature v) (rank := P.rank v)
  let targetEnum := primitiveOutputSlotEnumeration
    (sig := Selected.signature (U v)) (rank := P.rank v ∘ Subtype.val)
  let action := fun t : PrimitiveOutputSlot (P.signature v) (P.rank v) =>
    onDataCtx (some (.inl ⟨v, some t⟩)) (coefficientStructureSlotEquiv R C t)
  change HEq
    (action (sourceEnum.symm (sourceEnum
      (ambientSlotLift P U v (targetEnum.symm (targetEnum s))))))
    (coefficientStructureInputEquiv R (ambientRecordValue P U v C) (targetEnum s))
  have sourceStep := primitiveSlotAction_enum_heq action
    (ambientSlotLift P U v (targetEnum.symm (targetEnum s)))
  have targetStep := primitiveSlotAction_enum_heq
    (fun t => action (ambientSlotLift P U v t)) s
  have native : HEq (action (ambientSlotLift P U v s))
      (coefficientStructureSlotEquiv R (ambientRecordValue P U v C) s) := by
    cases s with
    | inl f =>
      simpa only [action, ambientSlotLift, diagramContextRuleData,
        diagramContextRuleType, ambientSlotKept, dif_pos f.1.property,
        eq_mpr_eq_cast, cast_heq_iff_heq] using
        heq_of_eq (ambientRecordValue_slot P U v C
          (.inl ⟨f.1.val, f.2⟩) f.1.property).symm
    | inr q =>
      simpa only [action, ambientSlotLift, diagramContextRuleData,
        diagramContextRuleType, ambientSlotKept, dif_pos q.1.property,
        eq_mpr_eq_cast, cast_heq_iff_heq] using
        heq_of_eq (ambientRecordValue_slot P U v C
          (.inr ⟨q.1.val, q.2⟩) q.1.property).symm
  have targetValue := coefficientStructureInputEquiv_enum_heq
    (ambientRecordValue P U v C) s
  exact sourceStep.trans (targetStep.trans (native.trans targetValue.symm))

/-- Every actual target whole-root placeholder reads the raw selected
source input tuple, with all scalar and vertex types transported together. -/
private theorem ambientWholeAssemblyInput_value
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s))
    (s : DiagramAssemblySlot Qctx) :
    cast (congrArg (diagramRuleData Qctx R)
      (ambientWholeAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s))
      (onDataCtx _ (x (ambientWholeAssemblyInput P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport s))) = rootValues x s := by
  cases s with
  | inl v => rfl
  | inr scalar => rcases scalar with ⟨e,s,i,j⟩ | (⟨p,j⟩ | i) <;> rfl

/-- Actual heterogeneous vertex assembly evaluates the selected original
record. Its degree and Law domain are derived entirely from the original
source rule domain and the proved native selection semantics. -/
private theorem diagramContextVertexTree_sound (v : P.shape.Vertex)
    (p : (wholeDiagramRules P R).Parameter (.vertex v .assemble))
    (values : (j : Fin ((diagramRuleShape P).arity (.vertex v .assemble))) →
      diagramRuleData P R ((diagramRuleShape P).inputType (.vertex v .assemble) j))
    (defined : (p,values) ∈ (wholeDiagramRules P R).domain (.vertex v .assemble)) :
    OpenRuleEvaluates (R := wholeDiagramRules Qctx R)
      (fun j => onDataCtx ((diagramRuleShape P).inputType (.vertex v .assemble) j) (values j))
      (diagramContextVertexTree P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v)
      (onDataCtx (some (.inl ⟨v, none⟩))
        ((wholeDiagramRules P R).interpret (.vertex v .assemble) ⟨(p,values),defined⟩)) := by
  let C : CoefficientStructure R (P.signature v) (P.rank v) :=
    (coefficientStructureInputEquiv R).symm values
  have same : coefficientStructureInputEquiv R C = values :=
    (coefficientStructureInputEquiv R).apply_symm_apply values
  have source : C.HasDegreeBounds (P.degree v) ∧
      ∀ l j ν, coeff ν ((P.equation v l).residual C.toNatural j) = 0 := defined
  have domain : (PUnit.unit, coefficientStructureInputEquiv R (ambientRecordValue P U v C)) ∈
      (wholeDiagramRules Qctx R).domain (.vertex v .assemble) := by
    apply (primitiveRecordRules_assemble_domain
      (sig := Selected.signature (U v)) (rank := P.rank v ∘ Subtype.val)
      R ((P.degree v).restrict (Selected.names (U v))) (selectedEquation (U v))
      PUnit.unit (coefficientStructureInputEquiv R (ambientRecordValue P U v C))).2
    rw [Equiv.symm_apply_apply]
    exact ⟨ambientRecordValue_bounded P U v C source.1,
      ambientRecordValue_laws P U v C source.2⟩
  have evaluated := OpenRuleEvaluates.app (R := wholeDiagramRules Qctx R)
    (Γ := fun j : Fin ((diagramRuleShape P).arity (.vertex v .assemble)) =>
      onTypeCtx ((diagramRuleShape P).inputType (.vertex v .assemble) j))
    (inputs := fun j => onDataCtx ((diagramRuleShape P).inputType (.vertex v .assemble) j) (values j))
    (.vertex v .assemble) PUnit.unit
    (fun j => openVariableAt (D := wholeDiagramRules Qctx R) (ambientAssemblyInput P U v j)
      (ambientAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v j))
    (coefficientStructureInputEquiv R (ambientRecordValue P U v C))
    (fun j => by
      let index := ambientAssemblyInput P U v j
      have inputType := ambientAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v j
      have placeholder := openVariableAt_evaluates (D := wholeDiagramRules Qctx R)
        (Γ := fun i : Fin ((diagramRuleShape P).arity (.vertex v .assemble)) =>
          onTypeCtx ((diagramRuleShape P).inputType (.vertex v .assemble) i))
        (fun i => onDataCtx ((diagramRuleShape P).inputType (.vertex v .assemble) i) (values i)) index inputType
      have valuesAt : values index = (coefficientStructureInputEquiv R C) index :=
        (congrFun same index).symm
      have readback : cast (congrArg (diagramRuleData Qctx R) inputType)
          (onDataCtx ((diagramRuleShape P).inputType (.vertex v .assemble) index) (values index)) =
          coefficientStructureInputEquiv R (ambientRecordValue P U v C) j :=
        (congrArg (fun x : diagramRuleData P R ((diagramRuleShape P).inputType (.vertex v .assemble) index) =>
          cast (congrArg (diagramRuleData Qctx R) inputType)
            (onDataCtx ((diagramRuleShape P).inputType (.vertex v .assemble) index) x)) valuesAt).trans
              (ambientAssemblyInput_value P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v C j)
      exact readback ▸ placeholder) domain
  change OpenRuleEvaluates (R := wholeDiagramRules Qctx R) (i := some (.inl ⟨v, none⟩))
    _ _ (ambientRecordValue P U v C)
  have recovered := (coefficientStructureInputEquiv R).symm_apply_apply (ambientRecordValue P U v C)
  exact recovered ▸ evaluated

/-- The actual target root open tree evaluates the constructed whole context
candidate from the original source rule's full domain. Its root inputs retain
original positions, all final equations and their uniquely determined inverses. -/
private theorem diagramContextRootTree_sound
    (p : (wholeDiagramRules P R).Parameter .assemble)
    (values : (j : Fin ((diagramRuleShape P).arity .assemble)) →
      diagramRuleData P R ((diagramRuleShape P).inputType .assemble j))
    (defined : (p,values) ∈ (wholeDiagramRules P R).domain .assemble) :
    OpenRuleEvaluates (R := wholeDiagramRules Qctx R)
      (fun j => onDataCtx ((diagramRuleShape P).inputType .assemble j) (values j))
      (diagramContextRootTree P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
      (onDataCtx none ((wholeDiagramRules P R).interpret .assemble ⟨(p,values),defined⟩)) := by
  let x := (diagramAssemblyInputsEquiv P R).symm values
  have same : diagramAssemblyInputsEquiv P R x = values := (diagramAssemblyInputsEquiv P R).apply_symm_apply values
  have source : DiagramAssemblyDefined P x := defined
  have target := diagramContextRootInputs_defined P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x source
  have evaluated := OpenRuleEvaluates.app (R := wholeDiagramRules Qctx R)
    (Γ := fun j : Fin ((diagramRuleShape P).arity .assemble) =>
      onTypeCtx ((diagramRuleShape P).inputType .assemble j))
    (inputs := fun j => onDataCtx ((diagramRuleShape P).inputType .assemble j) (values j))
    .assemble PUnit.unit
    (fun j =>
      let s := (diagramAssemblyEnumeration Qctx).symm j
      openVariableAt (D := wholeDiagramRules Qctx R)
        (Γ := fun i : Fin ((diagramRuleShape P).arity .assemble) =>
          onTypeCtx ((diagramRuleShape P).inputType .assemble i))
        (diagramAssemblyEnumeration P
          (ambientWholeAssemblyInput P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s))
        (by
          simpa only [diagramRuleShape, Equiv.symm_apply_apply] using
            (ambientWholeAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s)))
    (diagramAssemblyInputsEquiv Qctx R (rootValues x))
    (fun j => by
      let s := (diagramAssemblyEnumeration Qctx).symm j
      let sourceSlot := ambientWholeAssemblyInput P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s
      let sourceIndex := diagramAssemblyEnumeration P sourceSlot
      have inputType : onTypeCtx ((diagramRuleShape P).inputType .assemble sourceIndex) =
          diagramAssemblyType Qctx s := by
        simpa only [sourceIndex, diagramRuleShape, Equiv.symm_apply_apply] using
          (ambientWholeAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s)
      have placeholder := openVariableAt_evaluates (D := wholeDiagramRules Qctx R)
        (Γ := fun j : Fin ((diagramRuleShape P).arity .assemble) =>
          onTypeCtx ((diagramRuleShape P).inputType .assemble j))
        (fun j => onDataCtx ((diagramRuleShape P).inputType .assemble j) (values j)) sourceIndex inputType
      let action := fun t : DiagramAssemblySlot P =>
        onDataCtx (diagramAssemblyType P t) (x t)
      have valuesAt : values sourceIndex = (diagramAssemblyInputsEquiv P R x) sourceIndex :=
        (congrFun same sourceIndex).symm
      have sourceRead : HEq
          (onDataCtx ((diagramRuleShape P).inputType .assemble sourceIndex) (values sourceIndex))
          (action sourceSlot) :=
        (heq_of_eq (congrArg (onDataCtx ((diagramRuleShape P).inputType .assemble sourceIndex)) valuesAt)).trans
          (congr_arg_heq action ((diagramAssemblyEnumeration P).symm_apply_apply sourceSlot))
      have value := ambientWholeAssemblyInput_value P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x s
      have directRead : HEq (action sourceSlot) (rootValues x s) :=
        (cast_heq (congrArg (diagramRuleData Qctx R)
          (ambientWholeAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s))
          (action sourceSlot)).symm.trans (heq_of_eq value)
      have readback : cast (congrArg (diagramRuleData Qctx R) inputType)
          (onDataCtx ((diagramRuleShape P).inputType .assemble sourceIndex) (values sourceIndex)) = rootValues x s :=
        eq_of_heq ((cast_heq _ _).trans (sourceRead.trans directRead))
      rw [readback] at placeholder
      exact placeholder)
    (show (PUnit.unit, diagramAssemblyInputsEquiv Qctx R (rootValues x)) ∈
      (wholeDiagramRules Qctx R).domain .assemble by
        change DiagramAssemblyDefined Qctx ((diagramAssemblyInputsEquiv Qctx R).symm
          (diagramAssemblyInputsEquiv Qctx R (rootValues x)))
        rw [Equiv.symm_apply_apply]
        exact target)
  change OpenRuleEvaluates (R := wholeDiagramRules Qctx R) (i := none) _ _ (diagramContextCandidate P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
    (diagramAssemblyCandidate P x source).toSemantic)
  rw [← diagramContextRootInputs_candidate P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x source]
  simpa only [wholeDiagramRules, Equiv.symm_apply_apply] using evaluated

/-- Retype a complete evaluated open tree and each original placeholder
along one actual type equality. This transport preserves the original tree,
its parameter values and its evaluation; it supplies no rule soundness premise. -/
private theorem openRuleEvaluates_constant_cast
    {S : RuleShape.{u}} {D : RuleData.{u,u} S} {ι : Type wCtx}
    {s t : S.TypeName} (same : s = t)
    {inputs : ι → D.Data s} {e : OpenRuleExpr D (fun _ : ι => s) s} {x : D.Data s}
    (evaluated : OpenRuleEvaluates (R := D) (Γ := fun _ : ι => s) inputs e x) :
    OpenRuleEvaluates (R := D) (Γ := fun _ : ι => t)
      (fun j => cast (congrArg D.Data same) (inputs j))
      (cast (congrArg (fun i : S.TypeName => OpenRuleExpr D (fun _ : ι => i) i) same) e)
      (cast (congrArg D.Data same) x) := by
  cases same
  exact evaluated

/-- All original primitive rules are sound under the actual heterogeneous
whole-context substitution. Final root obligations are proved from their
original domains; no complete target candidate or equivalence is assumed. -/
theorem diagramContextSubstitution_sound : RuleExpressionSubstitutionSound subCtx onDataCtx := by
  classical
  intro r p values defined
  cases r with
  | vertex v r =>
    cases r with
    | arithmetic s a =>
      by_cases h : ambientSlotKept P U v s
      · have same : (some (.inl ⟨v, some (ambientSlotSelect P U v s h)⟩) : DiagramRuleType Qctx) =
            onTypeCtx (some (.inl ⟨v, some s⟩)) := by
          simp only [diagramContextRuleType, dif_pos h]
        have original := (ambientArithmeticSubstitution_sound P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport v s h) a p values (Set.mem_univ _)
        have transported := openRuleEvaluates_constant_cast (D := wholeDiagramRules Qctx R) same original
        simpa only [diagramContextSubstitution, diagramRuleShape, primitiveRecordShape,
          dif_pos h, diagramContextRuleData, eq_mpr_eq_cast] using transported
      · have same : (some (.inr PUnit.unit) : DiagramRuleType Qctx) =
            onTypeCtx (some (.inl ⟨v, some s⟩)) := by
          simp only [diagramContextRuleType, dif_neg h]
        have original := OpenRuleEvaluates.app (R := wholeDiagramRules Qctx R)
          (Γ := fun _ : Fin (arithmeticShape.arity a) => some (.inr PUnit.unit))
          (inputs := fun _ => (0 : R)) DiagramRule.scalar (0 : R)
          (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (Set.mem_univ _)
        have transported := openRuleEvaluates_constant_cast (D := wholeDiagramRules Qctx R) same original
        simpa only [diagramContextSubstitution, diagramRuleShape, primitiveRecordShape,
          dif_neg h, diagramContextRuleData, eq_mpr_eq_cast] using transported
    | assemble => exact diagramContextVertexTree_sound P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v p values defined
  | scalar =>
    exact OpenRuleEvaluates.app (R := wholeDiagramRules Qctx R) .scalar p
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (Set.mem_univ _)
  | assemble => exact diagramContextRootTree_sound P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport p values defined

/-- Actual closed trees, including every assembled whole candidate, evaluate
by the original context data action after genuine heterogeneous substitution. -/
theorem diagramContextSubstitution_evaluates
    {t : DiagramRuleType P} {e : RuleExpr (wholeDiagramRules P R) t}
    {x : diagramRuleData P R t} (evaluated : RuleEvaluates e x) :
    RuleEvaluates ((subCtx).expression e) (onDataCtx t x) :=
  (subCtx).expression_evaluates onDataCtx
    (diagramContextSubstitution_sound P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport) evaluated

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxCandidate" => diagramContextCandidate P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxSemantic" => diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxFunctor" => diagramContextFunctor P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- The full constructed context candidate commutes with every coefficient
map. The whole raw-coordinate square gives all data entries; the same actual
unit values then give inverse equality over arbitrary, possibly zero, rings. -/
theorem diagramContextCandidate_baseChange (D : SemanticDiagram P R) (b : R →ₐ[k] S) :
    ctxCandidate ((semanticDiagramCoefficientFunctor b).obj D) = (ctxCandidate D).mapCoefficients b := by
  have data : (ctxCandidate ((semanticDiagramCoefficientFunctor b).obj D)).data =
      ((ctxCandidate D).mapCoefficients b).data := by
    apply ((Qctx).rawCoordinateEquiv S).injective
    have changed := diagramContextNaturalData_coordinates P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport ((semanticDiagramCoefficientFunctor b).obj D)
    have original := diagramContextNaturalData_coordinates P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport D
    have scalar := selectedDiagramRawCoordinates_baseChange P U trees closed D b
    have mapped := PolynomialDiagramSpec.RawData.mapCoefficients_coordinates (ctxCandidate D).data b
    exact changed.trans (scalar.trans
      ((congrArg (fun values => fun c => b (values c)) original).symm.trans mapped.symm))
  apply CandidateDiagram.eq_of_data_inverse_eq data
  funext i
  have left := (ctxCandidate ((semanticDiagramCoefficientFunctor b).obj D)).unitEquation i
  have right := ((ctxCandidate D).mapCoefficients b).unitEquation i
  rw [data] at left
  exact inverseScalar_unique left right

/-- The same whole coefficient/context square holds at the original
independent native semantic objects, rather than only their coefficient images. -/
theorem diagramContextSemantic_baseChange (D : SemanticDiagram P R) (b : R →ₐ[k] S) :
    ctxSemantic ((semanticDiagramCoefficientFunctor b).obj D) =
      (semanticDiagramCoefficientFunctor b).obj (ctxSemantic D) := by
  have same := congrArg (fun c : CandidateDiagram Qctx S => c.toSemantic)
    (diagramContextCandidate_baseChange P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D b)
  have recovered := diagramContextCandidate_evaluate P U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport ((semanticDiagramCoefficientFunctor b).obj D)
  exact recovered.symm.trans same

/-- Every full GL comparison retains its exact original component at each
selected sort. Both its original forward and inverse family determine this
matrix unit, so no rank equality is inferred from invertibility. -/
theorem diagramContextComparison_matrices {D E : SemanticDiagram P R}
    (a : WholeDiagramComparison D E) (v : P.shape.Vertex) (s : Selected.SortName (U v)) :
    (diagramContextComparison P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport a).matrices v s =
      a.matrices v s.val := rfl

/-- Equality of full original matrices transfers across prescribed whole
object equalities without inserting an additional basis matrix. -/
private theorem comparisonHEq_of_matrices {A : Type u} [CommRing A] [Algebra k A]
    {P : PolynomialDiagramSpec k} {D E D' E' : SemanticDiagram P A}
    (p : D = D') (q : E = E') (a : D ⟶ E) (b : D' ⟶ E')
    (same : a.matrices = b.matrices) : HEq a b := by
  cases p
  cases q
  exact heq_of_eq (WholeDiagramComparison.matrices_injective same)

/-- Coefficient change and actual context restriction commute on all full
native whole comparisons. The one original vertex GL is used simultaneously
at every occurrence; both coefficient families and their original coherence
maps are those of the existing semantic coefficient functor. -/
theorem diagramContextFunctor_baseChange (b : R →ₐ[k] S) :
    ctxFunctor ⋙ semanticDiagramCoefficientFunctor b =
      semanticDiagramCoefficientFunctor b ⋙ ctxFunctor := by
  apply Functor.hext
  · intro D
    exact (diagramContextSemantic_baseChange P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D b).symm
  · intro D E a
    apply comparisonHEq_of_matrices
      (diagramContextSemantic_baseChange P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D b).symm
      (diagramContextSemantic_baseChange P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E b).symm
    funext v s
    change ((semanticDiagramCoefficientFunctor (P := Qctx) b).map
      (diagramContextComparison (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport a)).matrices v s =
      (diagramContextComparison (R := S) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
        ((semanticDiagramCoefficientFunctor (P := P) b).map a)).matrices v s
    rw [semanticDiagramCoefficientFunctor_map_matrices]
    change Matrix.GeneralLinearGroup.map b.toRingHom
      ((diagramContextComparison (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport a).matrices v s) =
      (diagramContextComparison (R := S) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
        ((semanticDiagramCoefficientFunctor (P := P) b).map a)).matrices v s
    rw [diagramContextComparison_matrices, diagramContextComparison_matrices,
      semanticDiagramCoefficientFunctor_map_matrices]
    rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "subCtx" => diagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "onDataCtx" => diagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "soundCtx" => diagramContextSubstitution_sound (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "candidateCtx" => candidateDiagramContextFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- The target syntax object is the actual heterogeneous substitution of
the original tree, including its actual retained assembly nodes. Evaluation
quotes are not substituted for the original generated source tree. -/
def diagramContextSyntaxObject
    (x : SyntaxGroupoid (wholeDiagramPresentation P (R := R))) :
    SyntaxGroupoid (wholeDiagramPresentation Qctx (R := R)) :=
  (CategoryTheory.Quotient.functor (RecordComparisonRelation (wholeDiagramRules Qctx R))).obj
    ((Quiver.FreeGroupoid.of
      (RuleVertex (RuleComparisonGraph.recordArrows (wholeDiagramRules Qctx R)))).obj
        ⟨(subCtx).candidate onDataCtx soundCtx x.as.as.candidate⟩)

/-- The actual substituted tree evaluates to the same native-derived
candidate action used for all original comparison arrows. -/
theorem diagramContextSyntaxObject_evaluation
    (x : SyntaxGroupoid (wholeDiagramPresentation P (R := R))) :
    (wholeDiagramNormalFormFunctor Qctx (R := R)).obj
      (diagramContextSyntaxObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x) =
      (wholeDiagramNormalFormFunctor P (R := R) ⋙ candidateCtx).obj x :=
  (subCtx).eval_candidate onDataCtx soundCtx x.as.as.candidate

/-- Transport every original comparison word through the established
normal-form full-Hom correspondence. Its endpoints are the actual substituted
trees, and its label is the full simultaneous native context comparison. -/
def diagramContextSyntaxArrow
    {x y : SyntaxGroupoid (wholeDiagramPresentation P (R := R))} (f : x ⟶ y) :
    diagramContextSyntaxObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x ⟶
      diagramContextSyntaxObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport y :=
  (wholeDiagramNormalFormFullyFaithful Qctx).preimage
    (eqToHom (diagramContextSyntaxObject_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x) ≫
      (wholeDiagramNormalFormFunctor P (R := R) ⋙ candidateCtx).map f ≫
        eqToHom (diagramContextSyntaxObject_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport y).symm)

/-- Full-Hom recovery yields the complete evaluated context comparison,
transported only at the actual substituted endpoints. All original words,
including products and inverses, are covered by this same statement. -/
theorem diagramContextSyntaxArrow_evaluation
    {x y : SyntaxGroupoid (wholeDiagramPresentation P (R := R))} (f : x ⟶ y) :
    (wholeDiagramNormalFormFunctor Qctx (R := R)).map
      (diagramContextSyntaxArrow P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport f) ≍
        (wholeDiagramNormalFormFunctor P (R := R) ⋙ candidateCtx).map f := by
  rw [diagramContextSyntaxArrow, (wholeDiagramNormalFormFullyFaithful Qctx).map_preimage]
  exact (conj_eqToHom_iff_heq _ _
    (diagramContextSyntaxObject_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x)
    (diagramContextSyntaxObject_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport y)).1 rfl

/-- The existing faithful division construction proves all syntax functor
laws from actual substituted objects and full evaluated comparison arrows.
No new word reduction or comparison normal form is introduced. -/
def diagramContextSyntaxFunctor :
    SyntaxGroupoid (wholeDiagramPresentation P (R := R)) ⥤
      SyntaxGroupoid (wholeDiagramPresentation Qctx (R := R)) :=
  Functor.Faithful.div (wholeDiagramNormalFormFunctor P (R := R) ⋙ candidateCtx)
    (wholeDiagramNormalFormFunctor Qctx (R := R))
    (diagramContextSyntaxObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
    (diagramContextSyntaxObject_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
    (diagramContextSyntaxArrow P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
    (fun {_ _} {f} => diagramContextSyntaxArrow_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport f)

/-- Evaluation and context transport commute on the entire actual syntax
functor, hence on every source object and every generated comparison word. -/
theorem diagramContextSyntaxFunctor_evaluation :
    diagramContextSyntaxFunctor P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport ⋙
      wholeDiagramNormalFormFunctor Qctx (R := R) = wholeDiagramNormalFormFunctor P (R := R) ⋙ candidateCtx := by
  apply Functor.hext
  · exact diagramContextSyntaxObject_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  · intro x y f
    exact diagramContextSyntaxArrow_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport f

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- Actual heterogeneous tree transport and independent native evaluation
commute on all original words. The original generic extraction counit removes
only the coefficient presentation introduced by the existing equivalence. -/
def diagramContextNativeEvaluationIso :
    diagramContextSyntaxFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport ⋙
      wholeDiagramEvaluation Qctx ≅
        wholeDiagramEvaluation P ⋙
          diagramContextFunctor P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport := by
  let F := diagramContextSyntaxFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  let N := wholeDiagramNormalFormFunctor Qctx (R := R)
  let E := candidateDiagramEvaluation (P := Qctx) (R := R)
  let C := diagramContextFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  have evaluated := CategoryTheory.Functor.isoWhiskerRight
    (eqToIso (diagramContextSyntaxFunctor_evaluation (R := R) P U trees closed
      fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)) E
  have extracted := CategoryTheory.Functor.isoWhiskerLeft (wholeDiagramEvaluation P ⋙ C)
    (semanticDiagramExtractionIso (P := Qctx) (R := R))
  exact (Functor.associator F N E).symm ≪≫ evaluated ≪≫ extracted ≪≫
    Functor.rightUnitor (wholeDiagramEvaluation P ⋙ C)

/-- Coefficient and context transport commute on the entire actual syntax
via a natural isomorphism. Its native comparison uses the proved whole square
and the original coefficient evaluation isomorphism on every native comparison.
No equality of independently generated arithmetic tree presentations is assumed. -/
def diagramContextSyntaxCoefficientIso (b : R →ₐ[k] S) :
    diagramContextSyntaxFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport ⋙
      wholeDiagramSyntaxCoefficientTransport (P := Qctx) b ≅
    wholeDiagramSyntaxCoefficientTransport (P := P) b ⋙
      diagramContextSyntaxFunctor (R := S) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport := by
  let C₀ := diagramContextSyntaxFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  let C₁ := diagramContextSyntaxFunctor (R := S) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  let Qb := wholeDiagramSyntaxCoefficientTransport (P := Qctx) b
  let Pb := wholeDiagramSyntaxCoefficientTransport (P := P) b
  let E₀ := wholeDiagramEvaluation P (R := R)
  let E₁ := wholeDiagramEvaluation P (R := S)
  let G₀ := wholeDiagramEvaluation Qctx (R := R)
  let G₁ := wholeDiagramEvaluation Qctx (R := S)
  let N₀ := diagramContextFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  let N₁ := diagramContextFunctor (R := S) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  let Qs := semanticDiagramCoefficientFunctor (P := Qctx) b
  let Ps := semanticDiagramCoefficientFunctor (P := P) b
  apply Functor.fullyFaithfulCancelRight G₁
  change (C₀ ⋙ Qb) ⋙ G₁ ≅ (Pb ⋙ C₁) ⋙ G₁
  exact Functor.associator C₀ Qb G₁ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft C₀ (wholeDiagramNativeCoefficientEvaluationIso (P := Qctx) b).symm ≪≫
    (Functor.associator C₀ G₀ Qs).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight
      (diagramContextNativeEvaluationIso (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport) Qs ≪≫
    Functor.associator E₀ N₀ Qs ≪≫
    CategoryTheory.Functor.isoWhiskerLeft E₀
      (eqToIso (diagramContextFunctor_baseChange P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport b)) ≪≫
    (Functor.associator E₀ Ps N₁).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (wholeDiagramNativeCoefficientEvaluationIso (P := P) b) N₁ ≪≫
    Functor.associator Pb E₁ N₁ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft Pb
      (diagramContextNativeEvaluationIso (R := S) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport).symm ≪≫
    (Functor.associator Pb C₁ G₁).symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
