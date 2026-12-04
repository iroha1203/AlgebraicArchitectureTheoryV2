import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalChanges
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonExamples

/-! # Horizontal composition on the actual full primitive signature

Construction 7.5 and Theorems 7.6–7.7 are tested on the existing two-sort
signature with total operations, relations, partial domains, partial values,
and quantities. Both edges use the genuine positive-conjunction replacement
of the relation. Their endpoints are independently chosen actual Part I models.

The first edge enlarges the relation and domain; the second flips both Boolean
carriers. The composite exercises every primitive clause and does not reflect
either relation membership or partial definedness. Separate full-domain chains
supply nonidentity endpoint comparisons and exclude candidate composites whose
second edge has a mismatching partial value or quantity.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.PrimitiveHorizontalExamples

open CategoryTheory PrimitiveComparisonExamples

/-- The relation replacement used on each edge is syntactically nonidentity. -/
theorem translation_nonidentity :
    interpretation.translation.relation () ≠
      (Interpretation.identity theory).translation.relation () := by
  intro impossible
  cases impossible

/-- The source has independently restricted relation and partial domain. -/
def source : Model theory := model false false

/-- The middle model has the same operations and full relation and domain. -/
def middle : Model theory := model true true

/-- The target is independently selected with full relation and domain. -/
def target : Model theory := model true true

/-- The first raw edge preserves every primitive while enlarging relation and domain. -/
def first : PrimitiveModelMap interpretation source middle :=
  ⟨fun _ x => x, restricted_to_full_preserves⟩

/-- The second raw edge changes both carriers by Boolean negation. -/
def second : PrimitiveModelMap interpretation middle target :=
  (PrimitiveGroupoidExamples.change Bool.not).comparison

/-- The raw horizontal composite retains the original independent endpoints. -/
def composite : PrimitiveModelMap (interpretation.comp interpretation) source target :=
  primitiveHorizontal first second

/-- Theorem 7.7's translated middle component gives Boolean negation on both sorts. -/
theorem composite_apply (s : Bool) (x : Bool) : composite.onSort s x = !x := rfl

/-- Theorem 7.6 reads back exactly this carrier function in the actual model category. -/
theorem model_readout (s : Bool) (x : Bool) :
    composite.toModelHom.hom.onSort s x = !x := rfl

/-- Theorem 7.7: the entire recovered arrow includes the actual pullback comparison κ. -/
theorem model_readout_composite :
    composite.toModelHom = primitiveHorizontalModelHom first second :=
  primitiveHorizontal_toModelHom first second

/-- A nontrivial two-variable input for the ordinary operation. -/
def totalInput : Assignment source.obj.carrier [false, false] :=
  Assignment.cons false (Assignment.cons true Assignment.empty)

/-- The ordinary-operation graph has the concrete mapped output `true`. -/
theorem total_clause :
    ((interpretation.comp interpretation).translation.operation (.total ())).Evaluates
      target.obj ((totalInput.map composite.onSort).mapSorts
        (interpretation.comp interpretation).onSort) true :=
  composite.preserves.total () totalInput

/-- The relation clause is exercised at an actual member of the restricted source relation. -/
theorem relation_clause :
    ((interpretation.comp interpretation).translation.relation ()).Holds target.obj
      (((input false true).map composite.onSort).mapSorts
        (interpretation.comp interpretation).onSort) :=
  composite.preserves.relation () (input false true) (Or.inr rfl)

/-- The partial-domain clause transports an actual source-domain input. -/
theorem domain_clause :
    ((interpretation.comp interpretation).translation.partialDomain ()).Holds target.obj
      (((input false true).map composite.onSort).mapSorts
        (interpretation.comp interpretation).onSort) :=
  composite.preserves.partialDomain () (input false true) (Or.inr rfl)

/-- The partial-value clause checks the mapped source value, in addition to definedness. -/
theorem partial_value_clause :
    ((interpretation.comp interpretation).translation.operation (.partialOp ())).Evaluates
      target.obj (((input false true).map composite.onSort).mapSorts
        (interpretation.comp interpretation).onSort) true :=
  composite.preserves.partialValue () ⟨input false true, Or.inr rfl⟩

/-- The quantity clause maps the second input coordinate at the declared value sort. -/
theorem quantity_clause :
    ((interpretation.comp interpretation).translation.operation (.quantity ())).Evaluates
      target.obj (((input false true).map composite.onSort).mapSorts
        (interpretation.comp interpretation).onSort) false :=
  composite.preserves.quantity () (input false true)

/-- The composite preserves domains forwards while the excluded source input remains excluded. -/
theorem composite_domain_not_reflected :
    ((interpretation.comp interpretation).translation.partialDomain ()).Holds target.obj
      (((input true false).map composite.onSort).mapSorts
        (interpretation.comp interpretation).onSort) ∧
      input true false ∉ source.obj.partialDomain () := by
  constructor
  · change true = true ∨ _
    exact Or.inl rfl
  · rintro (impossible | impossible) <;> cases impossible

/-- The twice-translated positive conjunction likewise has no reflection requirement. -/
theorem composite_relation_not_reflected :
    ((interpretation.comp interpretation).translation.relation ()).Holds target.obj
      (((input true false).map composite.onSort).mapSorts
        (interpretation.comp interpretation).onSort) ∧
      input true false ∉ source.obj.relation () := by
  constructor
  · change ((_ ∨ _) ∧ (_ ∨ _)) ∧ ((_ ∨ _) ∧ (_ ∨ _))
    exact ⟨⟨Or.inl rfl, Or.inl rfl⟩, ⟨Or.inl rfl, Or.inl rfl⟩⟩
  · rintro (impossible | impossible) <;> cases impossible

/-- A full-domain chain begins with the raw identity carrier under the nonidentity translation. -/
def fullFirst : PrimitiveModelMap interpretation
    PrimitiveGroupoidExamples.fullModel PrimitiveGroupoidExamples.fullModel :=
  (PrimitiveGroupoidExamples.change id).comparison

/-- A candidate identity composite cannot hide a changed partial value in its second edge.
The premise is discharged directly against the existing primitive negative fixture. -/
theorem changed_partial_composite_excluded :
    ¬ ∃ K : PrimitiveModelMap interpretation PrimitiveGroupoidExamples.fullModel changedPartial,
      ∀ s x, (primitiveHorizontal fullFirst K).onSort s x = x := by
  rintro ⟨K, same⟩
  apply changed_partial_value_fails
  have carrier_eq : K.onSort = (fun _ x => x) :=
    funext fun s => funext fun x => same s x
  exact carrier_eq ▸ K.preserves

/-- The quantity mismatch is independently excluded, even when the composite carrier is correct. -/
theorem changed_quantity_composite_excluded :
    ¬ ∃ K : PrimitiveModelMap interpretation PrimitiveGroupoidExamples.fullModel changedQuantity,
      ∀ s x, (primitiveHorizontal fullFirst K).onSort s x = x := by
  rintro ⟨K, same⟩
  apply changed_quantity_fails
  have carrier_eq : K.onSort = (fun _ x => x) :=
    funext fun s => funext fun x => same s x
  exact carrier_eq ▸ K.preserves

/-- Full-signature horizontal composites include the two distinct constant changes. -/
def constantComposite (b : Bool) : PrimitiveChange (interpretation.comp interpretation) :=
  ⟨PrimitiveGroupoidExamples.fullModel, PrimitiveGroupoidExamples.fullModel,
    primitiveHorizontal (PrimitiveGroupoidExamples.change (fun _ => false)).comparison
      (PrimitiveGroupoidExamples.change (fun _ => b)).comparison⟩

/-- A genuinely nonidentity source isomorphism preserves a noninjective horizontal composite. -/
def sourceComparison : PrimitiveComparison (constantComposite false) (constantComposite false) where
  sourceIso := PrimitiveGroupoidExamples.swap
  targetIso := Iso.refl _
  comm _ _ := rfl

/-- A nonidentity target isomorphism relates two different horizontal composites. -/
def targetComparison : PrimitiveComparison (constantComposite false) (constantComposite true) where
  sourceIso := Iso.refl _
  targetIso := PrimitiveGroupoidExamples.swap
  comm _ _ := rfl

/-- The comparison's nonidentity target action survives recovery to the actual comma category. -/
theorem comparison_readout :
    targetComparison.toCommaIso.hom.right.hom.onSort true false = true := rfl

/-- The constant horizontal change itself is noninjective, independently of its comparisons. -/
theorem constant_composite_not_injective :
    ¬ Function.Injective ((constantComposite false).comparison.onSort false) := by
  intro injective
  exact Bool.false_ne_true (injective (a₁ := false) (a₂ := true) rfl)

/-- The same source flip and identity target fail for the horizontal composite of identity carriers. -/
theorem identity_composite_square_fails :
    ¬ (∀ s x,
      (primitiveHorizontal fullFirst fullFirst).onSort s
          (PrimitiveGroupoidExamples.swap.hom.hom.onSort s x) =
        (Iso.refl PrimitiveGroupoidExamples.fullModel).hom.hom.onSort
          ((interpretation.comp interpretation).onSort s)
          ((primitiveHorizontal fullFirst fullFirst).onSort s x)) := by
  intro square
  exact Bool.false_ne_true (square false false).symm

end SHIGURE.SemanticChanges.PrimitiveHorizontalExamples
