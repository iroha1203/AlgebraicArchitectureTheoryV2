import Formal.SHIGURE.Part1.Signature

/-! # Structures with a common carrier family and named slots (§18.1)

## Implementation notes

We index the tables by the actual Part 1 arities and assignments. Booleans
and optional entries give an enumerable encoding even with empty outputs.
The absent case describes a domain bit, never a value of an output sort.
Every table decodes to a Structure satisfying (1.1). The reverse comparison
uses classical case distinction only to encode arbitrary predicates.
-/

namespace SHIGURE.Observation

universe u

/-- Common data retained across completions, additions, and revisions. -/
structure Frame (σ : Signature.{u}) where
  /-- The same sets are used literally in every structure. -/
  carrier : σ.SortType → Type u
  /-- Distinguished sorts whose carriers are the prescribed value sets. -/
  fixed : Set σ.SortType
  /-- Names are independent of the items where they occur. -/
  Slot : Type u
  /-- Each name has a single specified range. -/
  Value : Slot → Type u

variable {σ : Signature.{u}}

/-- A candidate structure and a simultaneous assignment of all slots. -/
structure World (F : Frame σ) where
  /-- Total tables require an output at every input. -/
  total : (f : σ.Total) → Assignment F.carrier (σ.totalArity f).inputs →
    F.carrier (σ.totalArity f).output
  /-- Full relation truth tables. -/
  relation : (r : σ.Rel) → Assignment F.carrier (σ.relInputs r) → Bool
  /-- A domain bit and an output exactly when it is set. -/
  partialOp : (p : σ.Partial) → Assignment F.carrier (σ.partialArity p).inputs →
    Option (F.carrier (σ.partialArity p).output)
  /-- Marked total tables. -/
  quantity : (q : σ.Quantity) → Assignment F.carrier (σ.quantityArity q).inputs →
    F.carrier (σ.quantityArity q).output
  /-- The assignment z of Definition 18.1. -/
  slot : (ξ : F.Slot) → F.Value ξ

namespace World

variable {F : Frame σ} (w : World F)

/-- Decode the structural component, retaining the actual Part 1 operations. -/
def model : Structure σ where
  carrier := F.carrier
  total := w.total
  relation := fun r x => w.relation r x = true
  partialDomain := fun p x => (w.partialOp p x).isSome
  partialValue := fun p x => (w.partialOp p x.val).get x.property
  quantity := w.quantity

/-- This also identifies the carriers at every designated fixed sort. -/
theorem model_carrier : w.model.carrier = F.carrier := rfl

/-- The graph records exactly the defined output. -/
theorem graph_partial (p : σ.Partial) (x) (y) :
    w.model.Graph (.partialOp p) x y ↔ w.partialOp p x = some y := by
  rw [Structure.graph_partial_iff]
  change (∃ h : (w.partialOp p x).isSome = true, (w.partialOp p x).get h = y) ↔ _
  cases w.partialOp p x <;> simp

/-- Absence of the domain entails absence of every output pair and conversely. -/
theorem undefined_iff (p : σ.Partial) (x) :
    x ∉ w.model.partialDomain p ↔ ∀ y, ¬ w.model.Graph (.partialOp p) x y := by
  simp only [graph_partial]
  change ¬ (w.partialOp p x).isSome = true ↔ _
  cases w.partialOp p x <;> simp

/-- All three kinds of graph satisfy (1.1) without further filtering. -/
theorem graph_laws :
    (∀ f, GraphPresentation.IsTotal (w.model.Graph (.total f))) ∧
    (∀ q, GraphPresentation.IsTotal (w.model.Graph (.quantity q))) ∧
    ∀ p, GraphPresentation.IsPartial (w.model.partialDomain p) (w.model.Graph (.partialOp p)) := by
  refine ⟨fun f => ⟨w.model.graph_rightUnique _, fun x => ⟨w.total f x, ?_⟩⟩,
    fun q => ⟨w.model.graph_rightUnique _, fun x => ⟨w.quantity q x, ?_⟩⟩,
    fun p => ⟨w.model.graph_rightUnique _, ?_, ?_⟩⟩
  · exact (w.model.graph_total_iff _ _ _).mpr rfl
  · exact (w.model.graph_quantity_iff _ _ _).mpr rfl
  · exact fun _ _ h => ((w.model.graph_partial_iff _ _ _).mp h).choose
  · exact fun x h => ⟨_, (w.model.graph_partial_iff _ _ _).mpr ⟨h, rfl⟩⟩

end World
end SHIGURE.Observation
