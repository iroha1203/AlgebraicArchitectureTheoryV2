import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisons
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMapExamples

/-! # Noninjective changes and nonidentity endpoint comparisons

These are actual two-sort Part I models with total and partial operations,
relations and quantities, under the nonidentity positive-formula translation.
The same endpoint isomorphisms both satisfy and fail the raw square depending
on the underlying primitive change.
-/

namespace SHIGURE.SemanticChanges.PrimitiveGroupoidExamples

open CategoryTheory PrimitiveComparisonExamples

/-- A model with full relation and partial domain, retaining all operations. -/
abbrev fullModel := model true true

/-- Every Boolean function commutes with the projection operations here. -/
def modelMap (f : Bool → Bool) : fullModel ⟶ fullModel :=
  ObjectProperty.homMk
    { onSort := fun _ => f
      total_comm := fun _ _ => rfl
      relation_mem := fun _ _ _ => Or.inl rfl
      partial_mem := fun _ _ _ => Or.inl rfl
      partial_comm := fun _ _ => rfl
      quantity_comm := fun _ _ => rfl }

/-- Simultaneously flipping both sorts is an actual model isomorphism. -/
def swap : fullModel ≅ fullModel where
  hom := modelMap Bool.not
  inv := modelMap Bool.not
  hom_inv_id := by
    apply Model.hom_ext
    intro s x
    cases x <;> rfl
  inv_hom_id := by
    apply Model.hom_ext
    intro s x
    cases x <;> rfl

/-- The pointwise primitive equations hold before constructing a model arrow. -/
theorem raw_preserves (f : Bool → Bool) :
    PrimitivePreserves interpretation fullModel fullModel (fun _ => f) where
  total op _ := (operation_evaluates_iff _ (.total op) _ _).2
    ((Structure.graph_total_iff _ _ _ _).2 rfl)
  relation r _ _ := (relation_holds_iff _ r _).2 (Or.inl rfl)
  partialDomain p _ _ := (domain_holds_iff _ p _).2 (Or.inl rfl)
  partialValue p _ := (operation_evaluates_iff _ (.partialOp p) _ _).2
    ((Structure.graph_partial_iff _ _ _ _).2 ⟨Or.inl rfl, rfl⟩)
  quantity q _ := (operation_evaluates_iff _ (.quantity q) _ _).2
    ((Structure.graph_quantity_iff _ _ _ _).2 rfl)

/-- Raw functions define the primitive change independently of a comma object. -/
def change (f : Bool → Bool) : PrimitiveChange interpretation :=
  ⟨fullModel, fullModel, ⟨fun _ => f, raw_preserves f⟩⟩

/-- A nonidentity source comparison can preserve a noninjective change. -/
def constantComparison : PrimitiveComparison (change (fun _ => false))
    (change (fun _ => false)) where
  sourceIso := swap
  targetIso := Iso.refl _
  comm _ _ := rfl

/-- Construction 7.5 example. The constant Boolean state component identifies two inputs,
illustrating the inclusion of noninvertible changes in Construction 7.4. -/
theorem constant_not_injective :
    ¬ Function.Injective ((change (fun _ => false)).comparison.onSort false) := by
  intro h
  exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

/-- The source component really changes a carrier element. -/
theorem source_comparison_nonidentity :
    constantComparison.sourceIso.hom.hom.onSort false false = true := rfl

/-- The very same endpoint isomorphisms fail the square for identity changes. -/
theorem identity_square_fails :
    ¬ (∀ s x, (change id).comparison.onSort s (swap.hom.hom.onSort s x) =
      (Iso.refl fullModel).hom.hom.onSort (interpretation.onSort s)
        ((change id).comparison.onSort s x)) := by
  intro h
  exact Bool.false_ne_true (h false false).symm

/-- A nonidentity target comparison relates two distinct constant changes. -/
def targetComparison : PrimitiveComparison (change (fun _ => false))
    (change (fun _ => true)) where
  sourceIso := Iso.refl _
  targetIso := swap
  comm _ _ := rfl

/-- Recovering an actual comma isomorphism retains the supplied target action. -/
theorem target_comparison_readout :
    targetComparison.toCommaIso.hom.right.hom.onSort true false = true := rfl

end SHIGURE.SemanticChanges.PrimitiveGroupoidExamples
