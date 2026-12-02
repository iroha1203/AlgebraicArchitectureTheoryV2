import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory

/-! # Raw native changes along a theory interpretation

Definition 8.1 tests the two written Law families and each translated primitive
on the original carrier map. A successful test supplies the state component of
a change in the set semantics of Setting 7.1.
-/

universe u

namespace SHIGURE.ConstrainedChanges

open CategoryTheory

/-- Two primitive structures and a carrier map along the specified sort translation. -/
structure RawNativeChange {S T : Theory.{u}} (i : Interpretation S T) where
  /-- Source structure before its Law test. -/
  X : Structure S.signature
  /-- Target structure before its Law test. -/
  Y : Structure T.signature
  /-- Recorded state map at every source sort. -/
  f (s : S.signature.SortType) : X.carrier s → Y.carrier (i.onSort s)

namespace RawNativeChange

variable {S T : Theory.{u}} {i : Interpretation S T} (x : RawNativeChange i)

/-- Apply the recorded functions and reindex the variables along the interpretation. -/
def mapAssignment {Γ : List S.signature.SortType} (a : Assignment x.X.carrier Γ) :
    Assignment x.Y.carrier (Γ.map i.onSort) :=
  (a.map x.f).mapSorts i.onSort

/-- Preservation tests evaluated directly on the target primitive structure. -/
structure rawPrimitivePreserves : Prop where
  /-- Every source graph edge evaluates to its image under the replacement term. -/
  operation (op : Operation S.signature) (a : Assignment x.X.carrier op.arity.inputs)
      (z : x.X.carrier op.arity.output) : x.X.Graph op a z →
      (i.translation.operation op).Evaluates x.Y (x.mapAssignment a) (x.f _ z)
  /-- Each true source relation satisfies the assigned formula after transport. -/
  relation (r : S.signature.Rel) (a : Assignment x.X.carrier (S.signature.relInputs r)) :
      a ∈ x.X.relation r → (i.translation.relation r).Holds x.Y (x.mapAssignment a)
  /-- Each source domain tuple satisfies the assigned domain formula after transport. -/
  partialDomain (p : S.signature.Partial)
      (a : Assignment x.X.carrier (S.signature.partialArity p).inputs) :
      a ∈ x.X.partialDomain p → (i.translation.partialDomain p).Holds x.Y (x.mapAssignment a)

/-- Independent membership test with an additional condition on the record. -/
def admissible (extra : Prop) : Prop :=
  S.Holds x.X ∧ T.Holds x.Y ∧ x.rawPrimitivePreserves ∧ extra

/-- Membership exposes both written Law tests, primitive preservation and the extra test. -/
theorem native_mem_iff (extra : Prop) : x.admissible extra ↔
    S.Holds x.X ∧ T.Holds x.Y ∧ x.rawPrimitivePreserves ∧ extra := Iff.rfl

/-- The operation test gives graph preservation into the lawful target's pullback. -/
private theorem pullbackGraph (hY : T.Holds x.Y) (hp : x.rawPrimitivePreserves)
    (op : Operation S.signature) (a : Assignment x.X.carrier op.arity.inputs)
    (z : x.X.carrier op.arity.output) (hz : x.X.Graph op a z) :
    (i.pullbackStructure x.Y hY).Graph op (a.map x.f) (x.f _ z) :=
  (i.pullback_graph_iff x.Y hY op _ _).2 (hp.operation op a z hz)

/-- Construct the actual structure map between the source model and the pulled-back target. -/
noncomputable def actualStructureMap (hX : S.Holds x.X) (hY : T.Holds x.Y)
    (hp : x.rawPrimitivePreserves) :
    StructureMap (⟨x.X, hX⟩ : Model S).obj (i.pullback.obj ⟨x.Y, hY⟩).obj where
  onSort := x.f
  total_comm g a := by
    have e := x.pullbackGraph hY hp (.total g) a _ ((x.X.graph_total_iff g a _).2 rfl)
    exact (((i.pullbackStructure x.Y hY).graph_total_iff g _ _).1 e).symm
  relation_mem r a ha :=
    (i.pullback_relation_iff x.Y hY r _).2 (hp.relation r a ha)
  partial_mem p a ha :=
    (i.pullback_partialDomain_iff x.Y hY p _).2 (hp.partialDomain p a ha)
  partial_comm p a := by
    have e := x.pullbackGraph hY hp (.partialOp p) a.val _
      ((x.X.graph_partial_iff p a.val _).2 ⟨a.property, rfl⟩)
    obtain ⟨_, value⟩ := ((i.pullbackStructure x.Y hY).graph_partial_iff p _ _).1 e
    exact value.symm
  quantity_comm q a := by
    have e := x.pullbackGraph hY hp (.quantity q) a _ ((x.X.graph_quantity_iff q a _).2 rfl)
    exact (((i.pullbackStructure x.Y hY).graph_quantity_iff q _ _).1 e).symm

/-- Bundle the structure map into the full subcategory cut out by the source Laws. -/
noncomputable def actualModelHom (hX : S.Holds x.X) (hY : T.Holds x.Y)
    (hp : x.rawPrimitivePreserves) :
    (⟨x.X, hX⟩ : Model S) ⟶ i.pullback.obj ⟨x.Y, hY⟩ :=
  ObjectProperty.homMk (x.actualStructureMap hX hY hp)

/-- A model homomorphism with the recorded carrier components discharges all primitive tests. -/
theorem preserves_of_hom (hX : S.Holds x.X) (hY : T.Holds x.Y)
    (h : (⟨x.X, hX⟩ : Model S) ⟶ i.pullback.obj ⟨x.Y, hY⟩)
    (components : ∀ s a, h.hom.onSort s a = x.f s a) : x.rawPrimitivePreserves := by
  have eqf : h.hom.onSort = x.f := funext fun s => funext (components s)
  constructor
  · intro op a z hz
    apply (i.pullback_graph_iff x.Y hY op (a.map x.f) (x.f _ z)).1
    rw [← eqf]
    exact h.hom.map_graph op a z hz
  · intro r a ha
    apply (i.pullback_relation_iff x.Y hY r (a.map x.f)).1
    rw [← eqf]
    exact h.hom.relation_mem r a ha
  · intro p a ha
    apply (i.pullback_partialDomain_iff x.Y hY p (a.map x.f)).1
    rw [← eqf]
    exact h.hom.partial_mem p a ha

/-- On lawful endpoints primitive preservation is equivalent to lifting precisely the given map. -/
theorem native_hom_iff (hX : S.Holds x.X) (hY : T.Holds x.Y) :
    x.rawPrimitivePreserves ↔ ∃ h : (⟨x.X, hX⟩ : Model S) ⟶ i.pullback.obj ⟨x.Y, hY⟩,
      ∀ s a, h.hom.onSort s a = x.f s a := by
  constructor
  · intro hp
    exact ⟨x.actualModelHom hX hY hp, fun _ _ => rfl⟩
  · rintro ⟨h, hc⟩
    exact x.preserves_of_hom hX hY h hc

/-- The carrier components characterize the constructed state arrow uniquely. -/
theorem native_hom_unique (hX : S.Holds x.X) (hY : T.Holds x.Y) (hp : x.rawPrimitivePreserves)
    (h : (⟨x.X, hX⟩ : Model S) ⟶ i.pullback.obj ⟨x.Y, hY⟩)
    (components : ∀ s a, h.hom.onSort s a = x.f s a) : h = x.actualModelHom hX hY hp :=
  Model.hom_ext components

/-- Read the primitive record as a theory-changing arrow in the set semantics of Setting 7.1. -/
noncomputable def actualChange (hX : S.Holds x.X) (hY : T.Holds x.Y)
    (hp : x.rawPrimitivePreserves) :
    TotalModel.ofModel S ⟨x.X, hX⟩ ⟶ TotalModel.ofModel T ⟨x.Y, hY⟩ :=
  TotalModel.homMk (Theory.ofInterpretation i) (x.actualModelHom hX hY hp)

/-- The actual change lies over the recorded translation. -/
theorem actualChange_base (hX : S.Holds x.X) (hY : T.Holds x.Y) (hp : x.rawPrimitivePreserves) :
    (x.actualChange hX hY hp).base = Theory.ofInterpretation i := rfl

/-- Every component of the actual change is the original state function. -/
theorem actualChange_state_onSort (hX : S.Holds x.X) (hY : T.Holds x.Y)
    (hp : x.rawPrimitivePreserves) (s : S.signature.SortType) (a : x.X.carrier s) :
    (TotalModel.state (x.actualChange hX hY hp)).hom.onSort s a = x.f s a := rfl

end RawNativeChange

end SHIGURE.ConstrainedChanges
