import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTranslationDiagrams
import Formal.SHIGURE.Part3.SemanticChanges.ReindexedComparisonInterpretation

/-!
# Primitive comparison equations on evaluated target programs

Construction 7.5 imposes the equations on maps into the independently
interpreted target carriers. Forward domain preservation and equality
of partial values have separate clauses. The fixed output of an
observation uses the identity specified by its common sort name.

Setting 7.1 identifies the actual pullback primitives with the evaluations
of the selected programs. Transport of individual arrows and inclusions
then identifies the six written equations with the semantic-map condition.
-/

open CategoryTheory

universe u v w t₀ t₁ h d l

namespace SHIGURE.SemanticChanges

variable {S T : Signature.{u}} {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁}
variable (r₀ : StructureRule.{u,v,w,t₀,h,d} S C O₀)

/-- Equations on two independent primitive diagrams before specifying
which output sorts are fixed. A partial value is compared on the factor
through its translated domain. -/
structure EvaluatedDiagramEquations {X Y : S.SortType → C} (A : PrimitiveDiagram r₀ X)
    (B : PrimitiveDiagram r₀ Y) (H : ∀ s, X s ⟶ Y s) : Prop where
  total (f : S.Total) : A.total f ≫ r₀.view.map (H _) =
    (r₀.input (S.totalArity f).inputs).map H ≫ B.total f
  relation (r : S.Rel) :
    ∃ k : (A.relation r : r₀.Ambient) ⟶ (B.relation r : r₀.Ambient),
      k ≫ (B.relation r).arrow = (A.relation r).arrow ≫ (r₀.input (S.relInputs r)).map H
  domain (p : S.Partial) :
    ∃ k : (A.domain p : r₀.Ambient) ⟶ (B.domain p : r₀.Ambient),
      k ≫ (B.domain p).arrow = (A.domain p).arrow ≫ (r₀.input (S.partialArity p).inputs).map H
  partialValue (p : S.Partial) (k : (A.domain p : r₀.Ambient) ⟶ (B.domain p : r₀.Ambient))
      (hk : k ≫ (B.domain p).arrow = (A.domain p).arrow ≫ (r₀.input (S.partialArity p).inputs).map H) :
    k ≫ B.partialValue p = A.partialValue p ≫ r₀.view.map (H _)
  quantity (q : S.Quantity) : A.quantity q ≫ r₀.view.map (H _) =
    (r₀.input (S.quantityArity q).inputs).map H ≫ B.quantity q

variable {r₀}

/-- Reverse an inclusion identification together with the partial value
carried on that same domain. -/
def PrimitiveDiagramAgreement.symm {Y : S.SortType → C} {A B : PrimitiveDiagram r₀ Y}
    (e : PrimitiveDiagramAgreement r₀ A B) : PrimitiveDiagramAgreement r₀ B A where
  total f := (e.total f).symm
  quantity q := (e.quantity q).symm
  relation r := ⟨(e.relation r).iso.symm, by
    rw [← (e.relation r).inclusion]
    exact (e.relation r).iso.inv_hom_id_assoc _⟩
  domain p := ⟨(e.domain p).iso.symm, by
    rw [← (e.domain p).inclusion]
    exact (e.domain p).iso.inv_hom_id_assoc _⟩
  partialValue p := by
    change (e.domain p).iso.inv ≫ A.partialValue p = B.partialValue p
    rw [← e.partialValue p, Iso.inv_hom_id_assoc]

/-- Replace the evaluated target by an individually identified diagram.
The same domain isomorphism transports the inclusion and its value. -/
theorem EvaluatedDiagramEquations.changeTarget {X Y : S.SortType → C}
    {A : PrimitiveDiagram r₀ X} {B B' : PrimitiveDiagram r₀ Y} {H : ∀ s, X s ⟶ Y s}
    (h : EvaluatedDiagramEquations r₀ A B H) (e : PrimitiveDiagramAgreement r₀ B B') :
    EvaluatedDiagramEquations r₀ A B' H where
  total f := by rw [← e.total]; exact h.total f
  quantity q := by rw [← e.quantity]; exact h.quantity q
  relation r := by
    obtain ⟨k, hk⟩ := h.relation r
    exact ⟨k ≫ (e.relation r).iso.hom, by rw [Category.assoc, (e.relation r).inclusion, hk]⟩
  domain p := by
    obtain ⟨k, hk⟩ := h.domain p
    exact ⟨k ≫ (e.domain p).iso.hom, by rw [Category.assoc, (e.domain p).inclusion, hk]⟩
  partialValue p k hk := by
    have inc := (e.symm.domain p).inclusion
    have val := e.symm.partialValue p
    change (e.domain p).iso.inv ≫ (B.domain p).arrow = (B'.domain p).arrow at inc
    change (e.domain p).iso.inv ≫ B.partialValue p = B'.partialValue p at val
    have h' := h.partialValue p (k ≫ (e.domain p).iso.inv) (by rw [Category.assoc, inc, hk])
    simpa only [Category.assoc, val] using h'

/-- A marked partial quantity uses both the translated domain and the
translated value on the resulting factor. -/
theorem EvaluatedDiagramEquations.partialQuantity {X Y : S.SortType → C}
    {A : PrimitiveDiagram r₀ X} {B : PrimitiveDiagram r₀ Y} {H : ∀ s, X s ⟶ Y s}
    (h : EvaluatedDiagramEquations r₀ A B H) (p : S.Partial) :
    ∃ k : (A.domain p : r₀.Ambient) ⟶ (B.domain p : r₀.Ambient),
      k ≫ (B.domain p).arrow = (A.domain p).arrow ≫ (r₀.input (S.partialArity p).inputs).map H ∧
      k ≫ B.partialValue p = A.partialValue p ≫ r₀.view.map (H _) := by
  obtain ⟨k, hk⟩ := h.domain p
  exact ⟨k, hk, h.partialValue p k hk⟩

private theorem equationsOnRule_iff {A B : O₀} (H : ∀ s, r₀.carrier A s ⟶ r₀.carrier B s) :
    EvaluatedDiagramEquations r₀ (primitiveAt r₀ A) (primitiveAt r₀ B) H ↔ r₀.Preserves H := by
  constructor
  · intro h
    exact ⟨h.total, h.relation, h.partialQuantity, h.quantity⟩
  · intro h
    refine ⟨h.total, h.relation, ?_, ?_, h.quantity⟩
    · intro p
      obtain ⟨k, hk, _⟩ := h.partialOp p
      exact ⟨k, hk⟩
    · intro p k hk
      obtain ⟨j, hj, hv⟩ := h.partialOp p
      have eq : k = j := (cancel_mono (r₀.domain B p).arrow).mp (hk.trans hj.symm)
      exact eq.symm ▸ hv

private theorem equationsOnReindexedRule_iff {A B : O₀} {Y : S.SortType → C}
    (same : r₀.carrier B = Y) (H : ∀ s, r₀.carrier A s ⟶ Y s) :
    EvaluatedDiagramEquations r₀ (primitiveAt r₀ A)
      (PrimitiveDiagram.reindex r₀ same (primitiveAt r₀ B)) H ↔
      r₀.Preserves (fun s => H s ≫ eqToHom (congrFun same s).symm) := by
  subst Y
  simpa only [PrimitiveDiagram.reindex, eqToHom_refl, Category.comp_id] using equationsOnRule_iff H

variable (r₀)
variable (r₁ : StructureRule.{u,v,w,t₁,h,d} T C O₁)
variable (σ : S.SortType → T.SortType) (sh : SharedSignature S T)
variable (names : sh.FixesSorts σ) (fixed : NamedFixedCarrierAgreement r₀ r₁ sh)

/-- Carrier equality on the shared sort obtained through the two embeddings
of its actual common name. -/
def writtenFixedAgreement : ReindexedFixedAgreement r₀ r₁ σ sh :=
  namedFixedCarrier_component r₀ r₁ σ sh names fixed

/-- Interpret each variable symbol in the independent target. The identity
on a fixed sort uses the comparison of the common name. -/
noncomputable def writtenComparisonComponent (x : ReindexedSymbolData r₀ r₁ σ sh) (s : S.SortType) :
    r₀.carrier x.source s ⟶ r₁.carrier x.target (σ s) := by
  classical
  exact if hs : s ∈ Set.range sh.left.onSort then
    eqToHom (writtenFixedAgreement r₀ r₁ σ sh names fixed x.source x.target s hs)
  else x.value ⟨s, hs⟩

/-- The component used for an observation's fixed value is the named
identity transport of its independent endpoints. -/
theorem writtenComparisonComponent_fixed (x : ReindexedSymbolData r₀ r₁ σ sh) (s : S.SortType)
    (hs : s ∈ Set.range sh.left.onSort) :
    writtenComparisonComponent r₀ r₁ σ sh names fixed x s =
      eqToHom (writtenFixedAgreement r₀ r₁ σ sh names fixed x.source x.target s hs) := by
  simp only [writtenComparisonComponent, dif_pos hs]

/-- Interpreting a newly written variable symbol returns its actual value. -/
theorem writtenComparisonComponent_variable (x : ReindexedSymbolData r₀ r₁ σ sh) (s : sh.VariableSort) :
    writtenComparisonComponent r₀ r₁ σ sh names fixed x s.val = x.value s := by
  simp only [writtenComparisonComponent, dif_neg s.property]

variable (D : WrittenInputComparison r₀ r₁ σ) {L : PrimitiveProgramLanguage.{u,l} T}
variable (E : TargetProgramEvaluation r₁ L) (w : WrittenPrimitivePrograms L σ)

/-- Construction 7.5 on the actual evaluated translation. Its five diagram
clauses and its fixed-output observation clause have no pullback argument. -/
def WrittenComparisonEquations (x : ReindexedSymbolData r₀ r₁ σ sh) : Prop :=
  let H := writtenComparisonComponent r₀ r₁ σ sh names fixed x
  let target := D.diagram E w x.target
  EvaluatedDiagramEquations r₀ (primitiveAt r₀ x.source) target H ∧
    ∀ (o : S.Total) (ho : (S.totalArity o).output ∈ Set.range sh.left.onSort),
      r₀.total x.source o ≫ r₀.view.map (eqToHom
        (writtenFixedAgreement r₀ r₁ σ sh names fixed x.source x.target (S.totalArity o).output ho)) =
        (r₀.input (S.totalArity o).inputs).map H ≫ target.total o

/-- Identify the independently interpreted target components with the
components in the existing semantic-arrow category. -/
theorem writtenComponents_intoPullback (P : r₁.Category ⥤ r₀.Category)
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P σ)
    (x : ReindexedSymbolData r₀ r₁ σ sh) :
    (fun s => writtenComparisonComponent r₀ r₁ σ sh names fixed x s ≫ eqToHom (carrierEq x.target s).symm) =
      reindexedCarrierMap r₀ r₁ P σ sh carrierEq (writtenFixedAgreement r₀ r₁ σ sh names fixed) x := by
  funext s
  by_cases hs : s ∈ Set.range sh.left.onSort
  · rw [writtenComparisonComponent_fixed r₀ r₁ σ sh names fixed x s hs,
      reindexedCarrierMap_fixed r₀ r₁ P σ sh _ _ x s hs, eqToHom_trans]
  · rw [writtenComparisonComponent_variable r₀ r₁ σ sh names fixed x ⟨s, hs⟩,
      reindexedCarrierMap_variable r₀ r₁ P σ sh _ _ x ⟨s, hs⟩]

/-- Setting 7.1 identifies each evaluated primitive with its actual
pullback primitive. Therefore the written equations are equivalent to
the semantic preservation condition on all allowable components. -/
theorem writtenComparisonEquations_iff_preserves (P : r₁.Category ⥤ r₀.Category)
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P σ)
    (agreement : PrimitivePullbackAgreement (r₀ := r₀) (r₁ := r₁) (L := L) (σ := σ) (D := D) E P carrierEq w)
    (x : ReindexedSymbolData r₀ r₁ σ sh) :
    WrittenComparisonEquations r₀ r₁ σ sh names fixed D E w x ↔
      r₀.Preserves (reindexedCarrierMap r₀ r₁ P σ sh carrierEq
        (writtenFixedAgreement r₀ r₁ σ sh names fixed) x) := by
  let H := writtenComparisonComponent r₀ r₁ σ sh names fixed x
  have raw := equationsOnReindexedRule_iff (r₀ := r₀) (A := x.source) (B := P.obj x.target)
    (funext (carrierEq x.target)) H
  change EvaluatedDiagramEquations r₀ _ _ H ↔
    r₀.Preserves (fun s => H s ≫ eqToHom (carrierEq x.target s).symm) at raw
  rw [writtenComponents_intoPullback r₀ r₁ σ sh names fixed P carrierEq x] at raw
  constructor
  · intro h
    exact raw.mp (h.1.changeTarget (agreement x.target).symm)
  · intro h
    have primitives := (raw.mpr h).changeTarget (agreement x.target)
    refine ⟨primitives, ?_⟩
    intro o ho
    have obs := primitives.total o
    change r₀.total x.source o ≫ r₀.view.map (writtenComparisonComponent r₀ r₁ σ sh names fixed x _) = _ at obs
    rw [writtenComparisonComponent_fixed r₀ r₁ σ sh names fixed x _ ho] at obs
    exact obs

end SHIGURE.SemanticChanges
