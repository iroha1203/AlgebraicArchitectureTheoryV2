import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorDeclarationContexts

/-! # The preimage of a tensor context on the shared vocabulary

## Implementation notes

Definition 2.2 fixes primitive names. At each endpoint of a change in Setting 7.1,
we select their preimages under the given signature embedding. Using subtypes keeps
the original names available even when several inputs of an operation have the same
sort. Attaching the membership proofs to the original list preserves their positions.
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {K P : Presentation k}
  (n : Subsignature K.signature P.signature) (U : Context P)

/-- Sorts in the fixed vocabulary whose ambient names occur in the endpoint context. -/
def retainedSort (s : K.signature.SortType) := Declaration.sort (n.val.onSort s) ∈ U.kept

/-- A fixed total operation is selected by the name of the operation itself. -/
def retainedTotal (f : K.signature.Total) := Declaration.total (n.val.onTotal f) ∈ U.kept

/-- A fixed quantity is selected by the name of the marked operation itself. -/
def retainedQuantity (q : K.signature.Quantity) := Declaration.quantity (n.val.onQuantity q) ∈ U.kept

/-- Setting 7.1: lift the ordered input list and output sort to the retained subtype using their closure witnesses. -/
private def readArity (a : Arity K.signature.SortType)
    (hi : ∀ s ∈ a.inputs, retainedSort n U s) (ho : retainedSort n U a.output) :
    Arity {s // retainedSort n U s} :=
  ⟨a.inputs.attach.map (fun s => ⟨s.val, hi _ s.property⟩), ⟨a.output, ho⟩⟩

omit [CommRing k] in
/-- Setting 7.1: closure in the selected presentation supplies every input position and output of a retained primitive. -/
private theorem retainedArity {a : Arity K.signature.SortType}
    {b : Arity U.selected.signature.SortType}
    (h : (⟨a.inputs.map n.val.onSort, n.val.onSort a.output⟩ : Arity P.signature.SortType) =
      ⟨b.inputs.map U.names.val.onSort, U.names.val.onSort b.output⟩) :
    (∀ s ∈ a.inputs, retainedSort n U s) ∧ retainedSort n U a.output := by
  constructor
  · intro s hs
    have hm : n.val.onSort s ∈ a.inputs.map n.val.onSort := List.mem_map.mpr ⟨s, hs, rfl⟩
    rw [show a.inputs.map n.val.onSort = b.inputs.map U.names.val.onSort from
      congrArg Arity.inputs h] at hm
    obtain ⟨t, _, ht⟩ := List.mem_map.mp hm
    exact ⟨t, ht⟩
  · exact ⟨b.output, (congrArg Arity.output h).symm⟩

omit [CommRing k] in
/-- Setting 7.1: a retained total-operation name carries its original ordered arity into the shared vocabulary. -/
private theorem retainedTotal_arity (f : {f // retainedTotal n U f}) :
    (∀ s ∈ (K.signature.totalArity f.val).inputs, retainedSort n U s) ∧
      retainedSort n U (K.signature.totalArity f.val).output := by
  obtain ⟨g, hg⟩ := f.property
  exact retainedArity n U ((n.val.totalArity f.val).trans
    ((congrArg P.signature.totalArity hg.symm).trans (U.names.val.totalArity g).symm))

omit [CommRing k] in
/-- Setting 7.1: a retained quantity name keeps the same ordered state inputs and output sort after restriction. -/
private theorem retainedQuantity_arity (q : {q // retainedQuantity n U q}) :
    (∀ s ∈ (K.signature.quantityArity q.val).inputs, retainedSort n U s) ∧
      retainedSort n U (K.signature.quantityArity q.val).output := by
  obtain ⟨r, hr⟩ := q.property
  exact retainedArity n U ((n.val.quantityArity q.val).trans
    ((congrArg P.signature.quantityArity hr.symm).trans (U.names.val.quantityArity r).symm))

/-- The shared full-domain signature retains the original ordered arguments and result sorts. -/
def sharedSignature : Signature.{u} where
  SortType := {s // retainedSort n U s}
  Total := {f // retainedTotal n U f}
  Quantity := {q // retainedQuantity n U q}
  Rel := PEmpty
  Partial := PEmpty
  totalArity f := readArity n U (K.signature.totalArity f.val)
    (retainedTotal_arity n U f).1 (retainedTotal_arity n U f).2
  quantityArity q := readArity n U (K.signature.quantityArity q.val)
    (retainedQuantity_arity n U q).1 (retainedQuantity_arity n U q).2
  relInputs r := nomatch r
  partialArity p := nomatch p

omit [CommRing k] in
/-- Setting 7.1: forgetting the retained-sort witnesses recovers the original arity, including repeated inputs. -/
private theorem readArity_val (a : Arity K.signature.SortType)
    (hi : ∀ s ∈ a.inputs, retainedSort n U s) (ho : retainedSort n U a.output) :
    (⟨(readArity n U a hi ho).inputs.map Subtype.val, (readArity n U a hi ho).output.val⟩ :
      Arity K.signature.SortType) = a := by
  change ⟨(a.inputs.attach.map (fun s => (⟨s.val, hi _ s.property⟩ : {s // retainedSort n U s}))).map
    Subtype.val, a.output⟩ = a
  rw [List.map_map]
  change ⟨a.inputs.attach.map Subtype.val, a.output⟩ = a
  rw [List.attach_map_subtype_val]

/-- Forgetting the retention proofs embeds the shared signature into the original fixed signature. -/
def sharedNames : Subsignature (sharedSignature n U) K.signature := ⟨{
  onSort := Subtype.val, onTotal := Subtype.val, onQuantity := Subtype.val
  onRel := PEmpty.elim, onPartial := PEmpty.elim
  totalArity := fun f => readArity_val n U _ (retainedTotal_arity n U f).1 (retainedTotal_arity n U f).2
  quantityArity := fun q => readArity_val n U _ (retainedQuantity_arity n U q).1 (retainedQuantity_arity n U q).2
  relInputs := (fun r => nomatch r)
  partialArity := (fun p => nomatch p) },
  Subtype.val_injective, Subtype.val_injective, (fun {r _} _ => nomatch r),
  (fun {p _} _ => nomatch p), Subtype.val_injective⟩

/-- Definition 2.2 fixes a structure on a closed primitive signature. The
selected reduct therefore carries its retained names and their ordered arities;
the reference is read from the original lawful model. -/
def sharedContext : Context K where
  selected := ⟨sharedSignature n U, ⟨⟨PEmpty.elim⟩, ⟨PEmpty.elim⟩⟩, PEmpty, PEmpty.elim⟩
  names := sharedNames n U
  lawName := PEmpty.elim
  injectiveLaw := fun {l _} _ => nomatch l
  law_eq := fun l => nomatch l

omit [CommRing k] in
/-- Membership in the shared context reads the corresponding sort in the ambient context. -/
theorem sharedContext_sort_iff (s : K.signature.SortType) :
    Declaration.sort s ∈ (sharedContext n U).kept ↔ retainedSort n U s :=
  ⟨fun ⟨t, ht⟩ => ht ▸ t.property, fun h => ⟨⟨s, h⟩, rfl⟩⟩

omit [CommRing k] in
/-- Enlarging an endpoint context enlarges its shared vocabulary for every kind of name. -/
theorem sharedContext_mono {U V : Context P} (h : U ≤ V) : sharedContext n U ≤ sharedContext n V := by
  intro d hd
  cases d with
  | sort s =>
    exact (sharedContext_sort_iff n V s).2 (@h (.sort (n.val.onSort s)) ((sharedContext_sort_iff n U s).1 hd))
  | total f =>
    obtain ⟨g, rfl⟩ := hd
    exact ⟨⟨g.val, @h (.total (n.val.onTotal g.val)) g.property⟩, rfl⟩
  | quantity q =>
    obtain ⟨r, rfl⟩ := hd
    exact ⟨⟨r.val, @h (.quantity (n.val.onQuantity r.val)) r.property⟩, rfl⟩
  | law l =>
    obtain ⟨j, _⟩ := hd
    exact nomatch j

namespace Specified
variable {K P : Specified.Presentation k} (n : Subsignature K.signature P.signature) (U : Specified.Context P)

/-- Recover the name inclusion on the full-domain portion of the signature. -/
def totalNames : Subsignature K.totalTheory.signature P.totalTheory.signature := ⟨{
  onSort := n.val.onSort, onTotal := n.val.onTotal, onQuantity := n.val.onQuantity
  onRel := K.totalTheory.fullDomain.noRelations.elim, onPartial := K.totalTheory.fullDomain.noPartial.elim
  totalArity := n.val.totalArity, quantityArity := n.val.quantityArity
  relInputs := K.totalTheory.fullDomain.noRelations.elim
  partialArity := K.totalTheory.fullDomain.noPartial.elim },
  n.property.1, n.property.2.1, (fun {r _} _ => K.totalTheory.fullDomain.noRelations.elim r),
  (fun {p _} _ => K.totalTheory.fullDomain.noPartial.elim p), n.property.2.2.2.2⟩

/-- Relation names and domain/value names have separate preimages. -/
def sharedContext : Specified.Context K where
  total := TensorTheory.sharedContext (totalNames n) U.total
  relations := n.val.onRel ⁻¹' U.relations
  partials := n.val.onPartial ⁻¹' U.partials
  relationInputs r s hs := by
    apply (sharedContext_sort_iff (totalNames n) U.total s).2
    apply U.relationInputs ⟨n.val.onRel r.val, r.property⟩
    rw [← show (K.relInputs r.val).map n.val.onSort = P.relInputs (n.val.onRel r.val) from n.val.relInputs r.val]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  partialInputs p s hs := by
    apply (sharedContext_sort_iff (totalNames n) U.total s).2
    apply U.partialInputs ⟨n.val.onPartial p.val, p.property⟩
    rw [← show (K.partialArity p.val).inputs.map n.val.onSort =
      (P.partialArity (n.val.onPartial p.val)).inputs from congrArg Arity.inputs (n.val.partialArity p.val)]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  partialOutput p := by
    apply (sharedContext_sort_iff (totalNames n) U.total _).2
    change Declaration.sort (n.val.onSort (K.partialArity p.val).output) ∈ U.total.kept
    rw [show n.val.onSort (K.partialArity p.val).output =
      (P.partialArity (n.val.onPartial p.val)).output from congrArg Arity.output (n.val.partialArity p.val)]
    exact U.partialOutput ⟨n.val.onPartial p.val, p.property⟩

omit [CommRing k] in
/-- Relation and partial-name preimages preserve inclusion along with the total declarations. -/
theorem sharedContext_mono {U V : Specified.Context P} (h : U ≤ V) :
    sharedContext n U ≤ sharedContext n V :=
  ⟨TensorTheory.sharedContext_mono (totalNames n) h.1, Set.preimage_mono h.2.1, Set.preimage_mono h.2.2⟩

end Specified
end SHIGURE.SemanticChanges.TensorTheory
