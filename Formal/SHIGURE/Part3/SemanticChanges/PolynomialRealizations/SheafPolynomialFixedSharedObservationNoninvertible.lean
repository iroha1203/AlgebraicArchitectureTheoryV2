import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedObservationCollapse

/-! # A noninvertible edge with the original observations fixed

## Implementation notes

Theorem 7.7 permits noninvertible changes. Reflect the idempotence
equation first along the fixed inclusion, using functoriality of the
vertical inclusion in the total category. Checking the composite after
specialization would unfold the entire row at the observation model.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared.ObservationExample

open CategoryTheory CategoryTheory.Limits SemanticChanges
open LocallyFreePolynomialModels NativeFixedReduct
open NativeCopyingTotalConsumers.ObservationFixture (chosen)
open SheafPolynomialBasicExamples (base)

/-- Theorem 7.7. The vertical inclusion preserves the idempotence
of an edge in one model fiber. -/
private theorem vertical_idempotent {J : Type*} [Category* J] (F : Jᵒᵖ ⥤ Cat)
    (i : J) {A : F.obj (Opposite.op i)} (H : A ⟶ A) (h : H ≫ H = H) :
    verticalArrow F i H ≫ verticalArrow F i H = verticalArrow F i H := by
  let I := Pseudofunctor.CoGrothendieck.ι F.toPseudoFunctor' i
  exact (I.map_comp H H).symm.trans (congrArg I.map h)

/-- Theorem 7.7. An idempotent endomorphism in the ambient category
remains idempotent in the fixed fiber if its value is fixed. -/
private theorem idempotent_in_fiber {C D : Type*} [Category* C] [Category* D]
    (p : C ⥤ D) {d : D} {x : p.Fiber d} (f : x ⟶ x)
    (h : f.val ≫ f.val = f.val) : f ≫ f = f :=
  Subtype.ext h

/-- Theorem 7.7. A nonidentity idempotent in any category is noninvertible. -/
private theorem not_isIso_of_idempotent {C : Type*} [Category* C] {X : C}
    (f : X ⟶ X) (idem : f ≫ f = f) (ne : f ≠ 𝟙 X) : ¬ IsIso f := by
  intro h
  exact ne ((cancel_mono f).mp (idem.trans (Category.id_comp f).symm))

/-- Theorem 7.7. Each coordinate of the collapse is zero or identity. -/
private theorem coordinate_idempotent {C : Type*} [Category* C] [HasZeroMorphisms C]
    (M : C) (b : Bool) :
    (if b then 𝟙 M else 0) ≫ (if b then 𝟙 M else 0) = (if b then 𝟙 M else 0) := by
  cases b <;> simp

/-- Theorem 7.7. The carrier collapse preserves its own image. -/
private theorem carrierChange_idempotent :
    carrierChange true ≫ carrierChange true = carrierChange true := by
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  rw [comp_onSort]
  exact coordinate_idempotent line (s.val && true)

/-- Theorem 7.7. The inclusion of a model fiber preserves composites of
vertical arrows. The fixed reduct inclusion reflects their equalities. -/
private theorem fixedVertical_not_isIso {J : Type*} [Category* J] (F : Jᵒᵖ ⥤ Cat)
    {D : Type*} [Category* D] (p : TotalCategory F.toPseudoFunctor' ⥤ D)
    {d : D} (x : p.Fiber d) (f : x ⟶ x)
    (H : x.val.fiber ⟶ x.val.fiber)
    (e : f.val = verticalArrow F x.val.base H) (h : H ≫ H = H)
    (ne : f ≠ 𝟙 x) : ¬ IsIso f := by
  refine not_isIso_of_idempotent f (idempotent_in_fiber p f ?_) ne
  rw [e]
  exact vertical_idempotent F x.val.base H h

/-- Theorem 7.7. The observation change retains the fixed value,
but has no inverse since the state collapse is idempotent. -/
theorem accepted_not_isIso : ¬ IsIso accepted :=
  fixedVertical_not_isIso row (totalReduct chosen larger base) object accepted
    (carrierChange true) rfl carrierChange_idempotent accepted_ne_id

end SHIGURE.PolynomialRealizations.FixedShared.ObservationExample
