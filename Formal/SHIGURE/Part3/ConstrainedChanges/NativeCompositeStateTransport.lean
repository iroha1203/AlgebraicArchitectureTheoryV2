import Formal.SHIGURE.Part3.ConstrainedChanges.NativeModelStateTransport
import Formal.SHIGURE.Part1.PullbackComparison

/-! # Two-stage transport for original interpreted models

Theorem 8.16's intermediate-domain hypothesis is used literally: the first
arbitrary lift lands in the second domain. The semantic arrow is composed in
the real Part I model categories, and its interpretation is the composite
original interpretation. Neither lift is made into a model homomorphism.
-/

universe u v

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeModelTransport

open CategoryTheory

variable {S₂ S₁ S₀ : Theory.{u}} (j : Interpretation S₂ S₁) (i : Interpretation S₁ S₀)
  {A₂ : Model S₂} {A₁ : Model S₁} {A₀ : Model S₀}
  (h₁₂ : A₂ ⟶ j.pullback.obj A₁) (h₀₁ : A₁ ⟶ i.pullback.obj A₀)

/-- Compose the actual model arrows with the existing strict pullback comparison. -/
def compositeModelMap : A₂ ⟶ (i.comp j).pullback.obj A₀ :=
  h₁₂ ≫ j.pullback.map h₀₁ ≫
    eqToHom ((Functor.congr_obj (Interpretation.pullback_comp i j) A₀).symm)

/-- The semantic state component is the actual composite of the two original functions. -/
theorem compositeModelMap_apply (s : S₂.signature.SortType) (x : A₂.obj.carrier s) :
    (compositeModelMap j i h₁₂ h₀₁).hom.onSort s x =
      h₀₁.hom.onSort (j.onSort s) (h₁₂.hom.onSort s x) := by
  simp only [compositeModelMap, Model.comp_apply, Interpretation.pullback_map_apply,
    Model.eqToHom_apply, cast_eq]

variable {s t : S₂.signature.SortType}
  (D₀ : Set (A₀.obj.carrier (i.onSort (j.onSort s))))
  (D₁ : Set (A₁.obj.carrier (j.onSort s)))
  (m₀₁ : D₀ → A₁.obj.carrier (j.onSort s))
  (m₁₂ : D₁ → A₂.obj.carrier s)
  (hm₀₁ : ∀ x, h₀₁.hom.onSort (j.onSort s) (m₀₁ x) = x.val)
  (hm₁₂ : ∀ x, h₁₂.hom.onSort s (m₁₂ x) = x.val)
  (inside : ∀ x, m₀₁ x ∈ D₁)

/-- The supplied intermediate subset condition constructs the composite missing edge. -/
def compositeLift (x : D₀) : A₂.obj.carrier s := m₁₂ ⟨m₀₁ x, inside x⟩

include hm₀₁ hm₁₂

/-- The two given triangle equations discharge the actual composite triangle equation. -/
theorem compositeLift_comm (x : D₀) :
    (compositeModelMap j i h₁₂ h₀₁).hom.onSort s (compositeLift j i D₀ D₁ m₀₁ m₁₂ inside x) = x.val := by
  rw [compositeModelMap_apply]
  change h₀₁.hom.onSort (j.onSort s) (h₁₂.hom.onSort s (m₁₂ ⟨m₀₁ x, inside x⟩)) = x.val
  rw [hm₁₂, hm₀₁]

/-- Two-stage arbitrary native lifts enter the existing monic-domain groupoid. -/
def compositeStateTransport : StateTransportGroupoid (Type u) :=
  stateTransport (compositeModelMap j i h₁₂ h₀₁) D₀
    (compositeLift j i D₀ D₁ m₀₁ m₁₂ inside)
    (compositeLift_comm (j := j) (i := i) (h₁₂ := h₁₂) (h₀₁ := h₀₁)
      (D₀ := D₀) (D₁ := D₁) (m₀₁ := m₀₁) (m₁₂ := m₁₂)
      (hm₀₁ := hm₀₁) (hm₁₂ := hm₁₂) (inside := inside))

/-- The composite uses the actual composite original term translation for every original word. -/
theorem composite_word_dom (w : OperationWord S₂.signature s t) (x : D₀)
    (hx : compositeLift j i D₀ D₁ m₀₁ m₁₂ inside x ∈ w.domain A₂.obj) :
    x.val ∈ w.translatedDomain (i.comp j) A₀.obj :=
  word_dom (compositeModelMap j i h₁₂ h₀₁) D₀
    (compositeLift j i D₀ D₁ m₀₁ m₁₂ inside)
    (compositeLift_comm (j := j) (i := i) (h₁₂ := h₁₂) (h₀₁ := h₀₁)
      (D₀ := D₀) (D₁ := D₁) (m₀₁ := m₀₁) (m₁₂ := m₁₂)
      (hm₀₁ := hm₀₁) (hm₁₂ := hm₁₂) (inside := inside)) w x hx

/-- Native observations commute after the two actual lifts and the composite translation. -/
theorem composite_word_observation (w : OperationWord S₂.signature s t) (x : D₀)
    (hx : compositeLift j i D₀ D₁ m₀₁ m₁₂ inside x ∈ w.domain A₂.obj)
    {O : Type v} (o₂ : A₂.obj.carrier t → O)
    (o₀ : A₀.obj.carrier ((i.comp j).onSort t) → O)
    (observes : ∀ y, o₀ ((compositeModelMap j i h₁₂ h₀₁).hom.onSort t y) = o₂ y) :
    o₀ ((w.translatedEval (i.comp j) A₀.obj x.val).get
      (composite_word_dom (j := j) (i := i) (h₁₂ := h₁₂) (h₀₁ := h₀₁)
        (D₀ := D₀) (D₁ := D₁) (m₀₁ := m₀₁) (m₁₂ := m₁₂)
        (hm₀₁ := hm₀₁) (hm₁₂ := hm₁₂) (inside := inside) w x hx)) =
      o₂ ((w.eval A₂.obj (compositeLift j i D₀ D₁ m₀₁ m₁₂ inside x)).get hx) :=
  word_observation (compositeModelMap j i h₁₂ h₀₁) D₀
    (compositeLift j i D₀ D₁ m₀₁ m₁₂ inside)
    (compositeLift_comm (j := j) (i := i) (h₁₂ := h₁₂) (h₀₁ := h₀₁)
      (D₀ := D₀) (D₁ := D₁) (m₀₁ := m₀₁) (m₁₂ := m₁₂)
      (hm₀₁ := hm₀₁) (hm₁₂ := hm₁₂) (inside := inside)) w x hx o₂ o₀ observes

end SHIGURE.ConstrainedChanges.NativeModelTransport
