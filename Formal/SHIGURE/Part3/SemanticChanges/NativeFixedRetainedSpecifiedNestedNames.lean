import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers

/-! # Named preimages of nested specified declaration contexts -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open RetainedPointwise.Specified.RawPullbacks

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}

omit [CommRing k] in
/-- The shared preimages inherit inclusion for all five kinds of primitive name. -/
theorem rawContext_mono (n : Subsignature K P.signature) {U V : Context P} (h : U ≤ V) :
    rawContext n U ≤ rawContext n V := by
  have shared := Specified.sharedContext_mono (K := RawShared.presentation (k := k) K) n h
  refine ⟨?_, shared.2.1, shared.2.2⟩
  intro d hd
  cases d with
  | sort s => exact shared.1 hd
  | total f => exact shared.1 hd
  | quantity q => exact shared.1 hd
  | law l => exact nomatch l

/-- Trace each retained declaration into the selected signature for the nested naming square of
Construction 7.5. -/
private abbrev retainedNames (n : Subsignature K P.signature) (U : Context P) :=
  RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K) n U

/-- Trace the same declarations into the shared signature to compare their names before and after
restriction in Construction 7.5. -/
private abbrev sharedNames (n : Subsignature K P.signature) (U : Context P) :=
  RetainedPointwise.Specified.sharedNames (K := RawShared.presentation (k := k) K) n U

/-- Compose the two inclusions on total signatures to view the shared preimage inside the original
Tensor theory in Setting 7.1. -/
private abbrev retainedAmbientContext (n : Subsignature K P.signature) (U : Context P) :
    TensorTheory.Context P.totalTheory where
  selected := (rawContext n U).total.selected
  names := by
    let outer := Specified.totalNames (K := RawShared.presentation (k := k) K) n
    let inner := (rawContext n U).total.names
    exact ⟨outer.val.comp inner.val, outer.property.1.comp inner.property.1,
      outer.property.2.1.comp inner.property.2.1,
      outer.property.2.2.1.comp inner.property.2.2.1,
      outer.property.2.2.2.1.comp inner.property.2.2.2.1,
      outer.property.2.2.2.2.comp inner.property.2.2.2.2⟩
  lawName := PEmpty.elim
  injectiveLaw := fun {l _} _ => nomatch l
  law_eq l := nomatch l

omit [CommRing k] in
/-- Use the defining membership of retained declarations to obtain the inclusion into the total
context required by Setting 7.1. -/
private theorem retainedAmbientInside (n : Subsignature K P.signature) (U : Context P) :
    retainedAmbientContext n U ≤ U.total := by
  intro d present
  cases d with
  | sort s =>
    obtain ⟨t, rfl⟩ := present
    exact t.property
  | total f =>
    obtain ⟨t, rfl⟩ := present
    exact t.property
  | quantity q =>
    obtain ⟨t, rfl⟩ := present
    exact t.property
  | law l =>
    obtain ⟨t, _⟩ := present
    exact nomatch t

/-- The retained sort name reads the same original ambient declaration. -/
private theorem retainedAmbientSort (n : Subsignature K P.signature) (U : Context P)
    (s : (rawContext n U).selected.signature.SortType) :
    U.total.names.val.onSort ((retainedNames n U).val.onSort s) =
      n.val.onSort ((sharedNames n U).val.onSort s) := by
  change U.total.names.val.onSort ((RetainedPointwise.retainedNames
    (K := (RawShared.presentation (k := k) K).totalTheory)
    (Specified.totalNames (K := RawShared.presentation (k := k) K) n) U.total).val.onSort s) = _
  unfold RetainedPointwise.retainedNames
  exact TensorTheory.Context.namesOfLE_sort (U := retainedAmbientContext n U) (V := U.total)
    (retainedAmbientInside n U) s

/-- The retained total operation reads the same original ambient declaration. -/
private theorem retainedAmbientTotal (n : Subsignature K P.signature) (U : Context P)
    (f : (rawContext n U).selected.signature.Total) :
    U.total.names.val.onTotal ((retainedNames n U).val.onTotal f) =
      n.val.onTotal ((sharedNames n U).val.onTotal f) := by
  change U.total.names.val.onTotal ((RetainedPointwise.retainedNames
    (K := (RawShared.presentation (k := k) K).totalTheory)
    (Specified.totalNames (K := RawShared.presentation (k := k) K) n) U.total).val.onTotal f) = _
  unfold RetainedPointwise.retainedNames
  exact TensorTheory.Context.namesOfLE_total (U := retainedAmbientContext n U) (V := U.total)
    (retainedAmbientInside n U) f

/-- The retained quantity reads the same original ambient declaration. -/
private theorem retainedAmbientQuantity (n : Subsignature K P.signature) (U : Context P)
    (q : (rawContext n U).selected.signature.Quantity) :
    U.total.names.val.onQuantity ((retainedNames n U).val.onQuantity q) =
      n.val.onQuantity ((sharedNames n U).val.onQuantity q) := by
  change U.total.names.val.onQuantity ((RetainedPointwise.retainedNames
    (K := (RawShared.presentation (k := k) K).totalTheory)
    (Specified.totalNames (K := RawShared.presentation (k := k) K) n) U.total).val.onQuantity q) = _
  unfold RetainedPointwise.retainedNames
  exact TensorTheory.Context.namesOfLE_quantity (U := retainedAmbientContext n U) (V := U.total)
    (retainedAmbientInside n U) q

/-- Reduce the nested square and triangle of Construction 7.5 to agreement on sorts, totals,
relations, partial operations and quantities. -/
private theorem named_eq {B C : Signature.{u}} {f g : SignatureNames B C}
    (sorts : f.onSort = g.onSort) (totals : f.onTotal = g.onTotal)
    (relations : f.onRel = g.onRel) (partials : f.onPartial = g.onPartial)
    (quantities : f.onQuantity = g.onQuantity) : f = g := by
  cases f
  cases g
  cases sorts
  cases totals
  cases relations
  cases partials
  cases quantities
  rfl

/-- The two actual named paths into the larger selected context agree on every primitive. -/
theorem nestedRetainedNameSquare (n : Subsignature K P.signature) {U V : Context P} (h : U ≤ V) :
    ((contextBetweenNames h).val.comp (retainedNames n U).val) =
      (retainedNames n V).val.comp (contextBetweenNames (rawContext_mono n h)).val := by
  let inside := rawContext_mono n h
  apply named_eq
  · funext s
    apply V.total.names.property.1
    exact (TensorTheory.Context.namesOfLE_sort h.1 _).trans
      ((retainedAmbientSort n U s).trans
        ((congrArg n.val.onSort (TensorTheory.Context.namesOfLE_sort inside.1 s).symm).trans
          (retainedAmbientSort n V ((contextBetweenNames inside).val.onSort s)).symm))
  · funext f
    apply V.total.names.property.2.1
    exact (TensorTheory.Context.namesOfLE_total h.1 _).trans
      ((retainedAmbientTotal n U f).trans
        ((congrArg n.val.onTotal (TensorTheory.Context.namesOfLE_total inside.1 f).symm).trans
          (retainedAmbientTotal n V ((contextBetweenNames inside).val.onTotal f)).symm))
  · funext r
    apply Subtype.ext
    rfl
  · funext p
    apply Subtype.ext
    rfl
  · funext q
    apply V.total.names.property.2.2.2.2
    exact (TensorTheory.Context.namesOfLE_quantity h.1 _).trans
      ((retainedAmbientQuantity n U q).trans
        ((congrArg n.val.onQuantity (TensorTheory.Context.namesOfLE_quantity inside.1 q).symm).trans
          (retainedAmbientQuantity n V ((contextBetweenNames inside).val.onQuantity q)).symm))

/-- Restricting the larger shared preimage reads exactly the smaller original shared names. -/
theorem nestedSharedNameTriangle (n : Subsignature K P.signature) {U V : Context P} (h : U ≤ V) :
    (sharedNames n V).val.comp (contextBetweenNames (rawContext_mono n h)).val = (sharedNames n U).val := by
  let inside := rawContext_mono n h
  apply named_eq
  · funext s
    exact TensorTheory.Context.namesOfLE_sort inside.1 s
  · funext f
    exact TensorTheory.Context.namesOfLE_total inside.1 f
  · rfl
  · rfl
  · funext q
    exact TensorTheory.Context.namesOfLE_quantity inside.1 q

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
