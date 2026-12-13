import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers

/-! # The actual shared names along nested ordinary tensor contexts -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}

/-- The context restricted to the original shared primitive names. -/
abbrev nestedSharedContext (n : Subsignature K P.signature) (U : Context P) :=
  RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory n) (B := P) n n U

omit [CommRing k] in
/-- The smaller whole primitive preimage includes into the larger one. -/
theorem nestedSharedContext_mono (n : Subsignature K P.signature) {U V : Context P} (h : U ≤ V) :
    nestedSharedContext n U ≤ nestedSharedContext n V := by
  have shared := TensorTheory.sharedContext_mono (K := sharedPrimitiveTheory n) n h
  intro d hd
  cases d with
  | sort s => exact shared hd
  | total t => exact shared hd
  | quantity q => exact shared hd
  | law l => exact nomatch l

/-- Use the retained primitive names to compare the two inclusions of each shared declaration in
Construction 7.5. -/
private abbrev targetNames (n : Subsignature K P.signature) (U : Context P) :=
  RetainedPointwise.retainedNames (K := sharedPrimitiveTheory n) n U

/-- Compose the primitive inclusion with the selected names to view the shared preimage as a context
of the original theory in Setting 7.1. -/
private abbrev targetAmbientContext (n : Subsignature K P.signature) (U : Context P) : Context P where
  selected := (nestedSharedContext n U).selected
  names := by
    let names := (nestedSharedContext n U).names
    exact ⟨n.val.comp names.val, n.property.1.comp names.property.1,
      n.property.2.1.comp names.property.2.1, n.property.2.2.1.comp names.property.2.2.1,
      n.property.2.2.2.1.comp names.property.2.2.2.1, n.property.2.2.2.2.comp names.property.2.2.2.2⟩
  lawName := PEmpty.elim
  injectiveLaw := fun {l _} _ => nomatch l
  law_eq l := nomatch l

omit [CommRing k] in
/-- Membership in the shared preimage puts each ambient declaration inside the selected context,
enabling the Setting 7.1 inclusion. -/
private theorem targetAmbientInside (n : Subsignature K P.signature) (U : Context P) :
    targetAmbientContext n U ≤ U := by
  intro d hd
  cases d with
  | sort s =>
    obtain ⟨t, rfl⟩ := hd
    exact t.property
  | total f =>
    obtain ⟨t, rfl⟩ := hd
    exact t.property
  | quantity q =>
    obtain ⟨t, rfl⟩ := hd
    exact t.property
  | law l =>
    obtain ⟨t, _⟩ := hd
    exact nomatch t

omit [CommRing k] in
/-- Trace a retained sort through the context inclusion to establish the sort component of the
Construction 7.5 naming square. -/
private theorem nameSort (n : Subsignature K P.signature) (U : Context P)
    (s : (nestedSharedContext n U).selected.signature.SortType) :
    U.names.val.onSort ((targetNames n U).val.onSort s) =
      n.val.onSort ((nestedSharedContext n U).names.val.onSort s) := by
  unfold targetNames RetainedPointwise.retainedNames
  exact Context.namesOfLE_sort (U := targetAmbientContext n U) (V := U) (targetAmbientInside n U) s

omit [CommRing k] in
/-- Use inclusion of the shared preimage to identify the original total operation in both routes of
the Construction 7.5 naming square. -/
private theorem nameTotal (n : Subsignature K P.signature) (U : Context P)
    (f : (nestedSharedContext n U).selected.signature.Total) :
    U.names.val.onTotal ((targetNames n U).val.onTotal f) =
      n.val.onTotal ((nestedSharedContext n U).names.val.onTotal f) := by
  unfold targetNames RetainedPointwise.retainedNames
  exact Context.namesOfLE_total (U := targetAmbientContext n U) (V := U) (targetAmbientInside n U) f

omit [CommRing k] in
/-- Read a retained quantity through the ambient inclusion to compare its two names after
restriction in Construction 7.5. -/
private theorem nameQuantity (n : Subsignature K P.signature) (U : Context P)
    (q : (nestedSharedContext n U).selected.signature.Quantity) :
    U.names.val.onQuantity ((targetNames n U).val.onQuantity q) =
      n.val.onQuantity ((nestedSharedContext n U).names.val.onQuantity q) := by
  unfold targetNames RetainedPointwise.retainedNames
  exact Context.namesOfLE_quantity (U := targetAmbientContext n U) (V := U) (targetAmbientInside n U) q

/-- Assemble agreement on all five declaration maps into the equality of signature names required
for nested restriction in Construction 7.5. -/
private theorem names_eq {B C : Signature.{u}} {f g : SignatureNames B C}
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

omit [CommRing k] in
/-- The two paths into the larger selected language preserve the same original typed names. -/
theorem nestedRetainedNameSquare (n : Subsignature K P.signature) {U V : Context P} (h : U ≤ V) :
    (Context.namesOfLE h).val.comp
        (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory n) n U).val =
      (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory n) n V).val.comp
        (Context.namesOfLE (nestedSharedContext_mono n h)).val := by
  let shared := nestedSharedContext_mono n h
  apply names_eq
  · funext s
    apply V.names.property.1
    exact (Context.namesOfLE_sort h _).trans ((nameSort n U s).trans
      ((congrArg n.val.onSort (Context.namesOfLE_sort shared s).symm).trans
        (nameSort n V ((Context.namesOfLE shared).val.onSort s)).symm))
  · funext f
    apply V.names.property.2.1
    exact (Context.namesOfLE_total h _).trans ((nameTotal n U f).trans
      ((congrArg n.val.onTotal (Context.namesOfLE_total shared f).symm).trans
        (nameTotal n V ((Context.namesOfLE shared).val.onTotal f)).symm))
  · funext r
    exact nomatch r
  · funext p
    exact nomatch p
  · funext q
    apply V.names.property.2.2.2.2
    exact (Context.namesOfLE_quantity h _).trans ((nameQuantity n U q).trans
      ((congrArg n.val.onQuantity (Context.namesOfLE_quantity shared q).symm).trans
        (nameQuantity n V ((Context.namesOfLE shared).val.onQuantity q)).symm))

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
