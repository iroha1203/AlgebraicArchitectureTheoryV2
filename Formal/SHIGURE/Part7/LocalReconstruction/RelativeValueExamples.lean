import Formal.SHIGURE.Part7.LocalReconstruction.RelativeValueFields
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeMarkExamples

/-! # Two-point tests for the evaluation entries of Setting 22.4

## Implementation notes

The exchange in Construction 20.5 changes the reading of the identity mark.
Changing only the value action or only the allowed set isolates two failures.
For the converse test we use the same input groupoid as the record groupoid.
Its exchange gives a comparison unavailable on the discrete record.
-/

namespace SHIGURE.Reconstruction.Relative.Examples

open CategoryTheory SolutionFamily SolutionFamily.TwoPoint

/-- The genuine action passes all tests in Setting 22.4 and carries the
initial reading to the value computed by the two graphs of (20.2a). -/
theorem two_point_value_fields :
    let d := ValueFields.read (evaluated ⊤)
    let p := Changes.identification model model (Iso.refl _)
    d.Valid ∧ d.value point ⟨()⟩ p = false ∧
      d.value point ⟨()⟩ (ValueFields.carry (fixed endpoint input) swap ⟨()⟩ p) = true :=
  ⟨ValueFields.valid_read _, rfl, swap_value_graphs.2.2⟩

/-- Freezing the action preserves every fixed-input comparison of
Construction 20.5. The exchange then violates (20.2a). -/
theorem trivial_action_not_valid :
    let d : ValueFields (fixed endpoint input) values.obj :=
      { ValueFields.read (evaluated ⊤) with act := fun _ x => x }
    let p := Changes.identification model model (Iso.refl _)
    (∀ (i : Inputs) {c e : Discrete Unit} (γ : c ⟶ e)
        (q : Changes.Identification (endpoint.obj c) (input.obj i))
        (r : Changes.Identification (endpoint.obj e) (input.obj i)),
        endpoint.map γ ≫ r.val.1 = q.val.1 → d.value i c q = d.value i e r) ∧
      d.value point ⟨()⟩ (ValueFields.carry (fixed endpoint input) swap ⟨()⟩ p) ≠
        d.act swap (d.value point ⟨()⟩ p) ∧ ¬ d.Valid := by
  intro d p
  refine ⟨?_, Ne.symm Bool.false_ne_true, ?_⟩
  · intro i c e γ q r
    exact two_point_value_fields.1.invariant i γ q r
  · intro h
    apply not_read_transport_trivial
    intro i j τ c α
    exact h.transport τ c (Changes.identification _ _ α)

/-- Restricting permission to the initial reading breaks forward
preservation in Setting 22.4 under the genuine exchange. -/
theorem singleton_permission_not_valid :
    let d : ValueFields (fixed endpoint input) values.obj :=
      { ValueFields.read (evaluated ⊤) with allow := fun _ x => x = false }
    d.allow point false ∧ ¬ d.allow point (d.act swap false) ∧ ¬ d.Valid := by
  intro d
  have h : ¬ d.allow point (d.act swap false) := Ne.symm Bool.false_ne_true
  exact ⟨rfl, h, fun hd => h (hd.preserve swap (x := false) rfl)⟩

/-- On records with the two-point symmetries, the Part 6 mark reading
satisfies (20.2a) everywhere but fails fixed-input invariance. -/
theorem mark_value_not_valid :
    let d : ValueFields (fixed input input) values.obj :=
      { act := fun τ x => values.map τ x
        allow := (evaluated ⊤).allowed.obj
        value := fun i c p => markValue i c ((Changes.identification _ _).symm p) }
    let p := Changes.identification model model (Iso.refl _)
    let q := Changes.identification model model (input.mapIso (asIso swap))
    (∀ {i j : Inputs} (τ : i ⟶ j) (c : Inputs)
        (p : Changes.Identification (input.obj c) (input.obj i)),
        d.value j c (ValueFields.carry (fixed input input) τ c p) = d.act τ (d.value i c p)) ∧
      input.map swap ≫ p.val.1 = q.val.1 ∧
      d.value point point q ≠ d.value point point p ∧ ¬ d.Valid := by
  intro d p q
  refine ⟨?_, Category.comp_id _, Ne.symm Bool.false_ne_true, ?_⟩
  · intro i j τ c r
    exact mark_transport τ c ((Changes.identification _ _).symm r)
  · intro h
    apply not_mark_invariant
    intro i c e γ α β
    exact h.invariant i γ (Changes.identification _ _ α) (Changes.identification _ _ β)

end SHIGURE.Reconstruction.Relative.Examples
