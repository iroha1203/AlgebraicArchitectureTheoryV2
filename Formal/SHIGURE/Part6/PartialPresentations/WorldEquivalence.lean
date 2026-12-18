import Formal.SHIGURE.Part6.PartialPresentations.World

/-! # The ambient pairs of Definition 18.1

## Implementation notes

The tables in `World` support finite enumeration when the data are finite.
The comparison with Part 1 uses literal equality of carriers because records
refer to specific inputs and outputs. In the reverse direction mathlib's
`Equiv.propEquivBool` and `Part.equivOption` encode arbitrary relations and
partial operations without requiring decidability or default output values.
-/

namespace SHIGURE.Observation.World

universe u
variable {σ : Signature.{u}} {F : Frame σ}

/-- The Part 1 partial evaluation of a world is the corresponding optional entry. -/
theorem applyOp_partial (w : World F) (p : σ.Partial) (x) :
    w.model.applyOp (.partialOp p) x = Part.ofOption (w.partialOp p x) :=
  (Part.ofOption_eq_get _).symm

/-- Encode a structure on the prescribed carriers and the assignment of Definition 18.1. -/
noncomputable def ofModel (A : Structure σ) (h : A.carrier = F.carrier)
    (z : (ξ : F.Slot) → F.Value ξ) : World F := by
  obtain ⟨C, t, r, d, v, q⟩ := A
  change C = F.carrier at h
  subst C
  exact {
    total := t
    relation := fun i x => Equiv.propEquivBool (x ∈ r i)
    partialOp := fun p x => Part.equivOption ⟨x ∈ d p, fun hx => v p ⟨x, hx⟩⟩
    quantity := q
    slot := z }

/-- Encoding the model and slots recovers every table, even at empty sorts. -/
theorem ofModel_model (w : World F) :
    ofModel w.model w.model_carrier w.slot = w := by
  refine congrArg₂ (fun r v => World.mk (F := F) w.total r v w.quantity w.slot) ?_ ?_
  · funext i x
    exact Equiv.propEquivBool.apply_symm_apply (w.relation i x)
  · funext p x
    change Part.equivOption (w.model.applyOp (.partialOp p) x) = w.partialOp p x
    rw [applyOp_partial]
    exact Part.equivOption.apply_symm_apply _

/-- The inverse encoding leaves the entire named assignment of Definition 18.1 intact. -/
theorem slot_ofModel (A : Structure σ) (h : A.carrier = F.carrier)
    (z : (ξ : F.Slot) → F.Value ξ) : (ofModel A h z).slot = z := by
  obtain ⟨C, t, r, d, v, q⟩ := A
  change C = F.carrier at h
  subst C
  rfl

/-- Every Part 1 structure on the designated carriers is recovered, including
the partial values as functions on their original domains. -/
theorem model_ofModel (A : Structure σ) (h : A.carrier = F.carrier)
    (z : (ξ : F.Slot) → F.Value ξ) : (ofModel A h z).model = A := by
  obtain ⟨C, t, r, d, v, q⟩ := A
  change C = F.carrier at h
  subst C
  let A : Structure σ := ⟨F.carrier, t, r, d, v, q⟩
  let w := ofModel A (F := F) rfl z
  have eval (p : σ.Partial) (x) :
      w.model.applyOp (.partialOp p) x = A.applyOp (.partialOp p) x := by
    rw [applyOp_partial]
    exact Part.equivOption.symm_apply_apply (A.applyOp (.partialOp p) x)
  have dom : w.model.partialDomain = A.partialDomain :=
    funext fun p => funext fun x => congrArg Part.Dom (eval p x)
  refine Structure.ext rfl HEq.rfl ?_ (heq_of_eq dom) ?_ HEq.rfl
  · apply heq_of_eq
    funext i x
    exact Equiv.propEquivBool.symm_apply_apply (x ∈ r i)
  · apply Structure.partialValue_heq dom
    intro p x hx
    exact Part.get_eq_get_of_eq _ x.property (eval p x.val)

/-- The tables represent precisely the structure and assignment pairs of
Definition 18.1 before imposing the background and the records. -/
noncomputable def modelEquiv (F : Frame σ) :
    World F ≃ ({A : Structure σ // A.carrier = F.carrier} × ((ξ : F.Slot) → F.Value ξ)) where
  toFun w := (⟨w.model, w.model_carrier⟩, w.slot)
  invFun a := ofModel a.1.val a.1.property a.2
  left_inv := ofModel_model
  right_inv a := Prod.ext (Subtype.ext (model_ofModel a.1.val a.1.property a.2))
    (slot_ofModel a.1.val a.1.property a.2)

/-- The forward comparison of Definition 18.1 reads the model and slots directly. -/
theorem modelEquiv_apply (w : World F) :
    modelEquiv F w = (⟨w.model, w.model_carrier⟩, w.slot) := rfl

/-- The inverse comparison uses the fixed-carrier proof to encode the structure. -/
theorem modelEquiv_symm_apply (A : Structure σ) (h : A.carrier = F.carrier)
    (z : (ξ : F.Slot) → F.Value ξ) :
    (modelEquiv F).symm (⟨A, h⟩, z) = ofModel A h z := rfl

/-- A structure and its named assignment determine at most one world. -/
@[ext] theorem ext {w w' : World F} (model : w.model = w'.model) (slot : w.slot = w'.slot) :
    w = w' :=
  (modelEquiv F).injective (Prod.ext (Subtype.ext model) slot)

end SHIGURE.Observation.World
