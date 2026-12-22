import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialBoundedRestrictions

/-! # Identity, composition and interchange for supported bounded tables

## Implementation notes

A supported restriction uses an equality of the original functors.
Lifting the corresponding comparison to a full subcategory retains that
equality and its specific transport isomorphism. Hence the three bounded
comparisons are exactly the transports in the strict restriction squares.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations
  SemanticChanges DeclarationContext Selection

noncomputable section

section Transport

variable {A B C : Type*} [Category A] [Category B] [Category C]
  {p : ObjectProperty C} {F G : A ⥤ p.FullSubcategory}

/-- A full object condition does not hide equality of functors. -/
theorem forget_injective (e : F ⋙ p.ι = G ⋙ p.ι) : F = G :=
  ModelTable.cancel_embedding p.ι (fun _ _ h => ObjectProperty.FullSubcategory.ext h)
    (fun _ _ _ _ h => ObjectProperty.hom_ext _ h) e

/-- Lifting an equality comparison retains its exact transport. -/
theorem liftComparison_transport (e : F ⋙ p.ι = G ⋙ p.ι) :
    liftComparison (eqToIso e) = eqToIso (forget_injective e) := by
  have h := forget_injective e
  subst G
  apply Iso.ext
  apply NatTrans.ext
  funext a
  rfl

/-- Whiskering an equality comparison is the corresponding functor transport. -/
theorem left_transport (i : A ⥤ B) {L R : B ⥤ C} (h : L = R) :
    Functor.isoWhiskerLeft i (eqToIso h) = eqToIso (congrArg (fun k => i ⋙ k) h) := by
  subst R
  rfl

variable (p : ObjectProperty A) (q : ObjectProperty B) (r : ObjectProperty C)

/-- The strict unit restricts to the full subcategory of admissible objects. -/
theorem retainUnit_eq {F : A ⥤ A} (e : F = 𝟭 _)
    (h : ∀ a : p.FullSubcategory, p (F.obj a.obj)) :
    p.lift (p.ι ⋙ F) h = 𝟭 _ :=
  forget_injective (congrArg (fun f => p.ι ⋙ f) e)

/-- Retaining a strict unit gives the canonical identity comparison. -/
theorem retainUnit_transport {F : A ⥤ A} (e : F = 𝟭 _)
    (h : ∀ a : p.FullSubcategory, p (F.obj a.obj)) :
    retainUnit p (eqToIso e) h =
      eqToIso (retainUnit_eq p e h) := by
  subst F
  apply Iso.ext
  apply NatTrans.ext
  funext a
  rfl

/-- Strict composition restricts when each of the three functors preserves admissibility. -/
theorem retainComposite_eq {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C}
    (e : F ⋙ G = H)
    (hF : ∀ a : p.FullSubcategory, q (F.obj a.obj))
    (hG : ∀ b : q.FullSubcategory, r (G.obj b.obj))
    (hH : ∀ a : p.FullSubcategory, r (H.obj a.obj)) :
    q.lift (p.ι ⋙ F) hF ⋙ r.lift (q.ι ⋙ G) hG = r.lift (p.ι ⋙ H) hH :=
  forget_injective (congrArg (fun f => p.ι ⋙ f) e)

/-- Restricting a strict composite gives precisely its transport. -/
theorem retainComposite_transport {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C}
    (e : F ⋙ G = H)
    (hF : ∀ a : p.FullSubcategory, q (F.obj a.obj))
    (hG : ∀ b : q.FullSubcategory, r (G.obj b.obj))
    (hH : ∀ a : p.FullSubcategory, r (H.obj a.obj)) :
    retainComposite p q r (eqToIso e) hF hG hH =
      eqToIso (retainComposite_eq p q r e hF hG hH) := by
  subst H
  apply Iso.ext
  apply NatTrans.ext
  funext a
  rfl

/-- A strict square restricts to four full subcategories. -/
theorem retainSquare_eq {D : Type*} [Category D] (s : ObjectProperty D)
    {F : A ⥤ B} {G : B ⥤ D} {H : A ⥤ C} {K : C ⥤ D} (e : F ⋙ G = H ⋙ K)
    (hF : ∀ a : p.FullSubcategory, q (F.obj a.obj))
    (hG : ∀ b : q.FullSubcategory, s (G.obj b.obj))
    (hH : ∀ a : p.FullSubcategory, r (H.obj a.obj))
    (hK : ∀ c : r.FullSubcategory, s (K.obj c.obj)) :
    q.lift (p.ι ⋙ F) hF ⋙ s.lift (q.ι ⋙ G) hG =
      r.lift (p.ι ⋙ H) hH ⋙ s.lift (r.ι ⋙ K) hK :=
  forget_injective (congrArg (fun f => p.ι ⋙ f) e)

/-- A strict square remains strict after restriction, with the same equality comparison. -/
theorem retainSquare_transport {D : Type*} [Category D] (s : ObjectProperty D)
    {F : A ⥤ B} {G : B ⥤ D} {H : A ⥤ C} {K : C ⥤ D} (e : F ⋙ G = H ⋙ K)
    (hF : ∀ a : p.FullSubcategory, q (F.obj a.obj))
    (hG : ∀ b : q.FullSubcategory, s (G.obj b.obj))
    (hH : ∀ a : p.FullSubcategory, r (H.obj a.obj))
    (hK : ∀ c : r.FullSubcategory, s (K.obj c.obj)) :
    retainSquare p q r s (eqToIso e) hF hG hH hK =
      eqToIso (retainSquare_eq p q r s e hF hG hH hK) := by
  change liftComparison (F := q.lift (p.ι ⋙ F) hF ⋙ s.lift (q.ι ⋙ G) hG)
    (G := r.lift (p.ι ⋙ H) hH ⋙ s.lift (r.ι ⋙ K) hK)
    (Functor.isoWhiskerLeft p.ι (eqToIso e)) = _
  rw [left_transport]
  exact liftComparison_transport _

/-- Whiskering a strict composite and then applying a strict square
is transport along the composite equality. -/
theorem transport_paste (K : B ⥤ C) {M N : A ⥤ B} {L : A ⥤ C} (e : M = N)
    (t : N ⋙ K = L) :
    Functor.isoWhiskerRight (eqToIso e) K ≪≫ eqToIso t =
      eqToIso ((congrArg (fun H => H ⋙ K) e).trans t) := by
  subst M L
  apply Iso.ext
  apply NatTrans.ext
  funext a
  exact (Category.comp_id _).trans (K.map_id _)

end Transport

namespace ModelTable

variable {X Y : Scheme.{u}} {P : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {U V W : DeclarationContext P}

/-- Restricting to the entire context acts strictly as the identity. -/
theorem boundedRestriction_id (X : Scheme.{u}) (U : DeclarationContext P)
    (rank : Selected.SortName U → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature U)) :
    boundedRestriction X (le_refl U) rank d = 𝟭 _ :=
  retainUnit_eq (tableCondition X (Selected.theory U) rank d) (restriction_id X U)
    (fun A => restriction_degrees (le_refl U) A.obj A.property)

/-- The previously retained identity comparison is precisely this equality's transport. -/
theorem boundedRestriction_id_iso (X : Scheme.{u}) (U : DeclarationContext P)
    (rank : Selected.SortName U → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature U)) :
    boundedRestrictionId X U rank d = eqToIso (boundedRestriction_id X U rank d) :=
  retainUnit_transport (tableCondition X (Selected.theory U) rank d) (restriction_id X U)
    (fun A => restriction_degrees (le_refl U) A.obj A.property)

/-- Strict equality for successive supported restrictions of bounded tables. -/
theorem boundedRestriction_comp (X : Scheme.{u}) (h : U ≤ V) (k : V ≤ W)
    (rank : Selected.SortName W → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature W)) :
    boundedRestriction X k rank d ⋙
      boundedRestriction X h (rank ∘ (Selected.namesOfLE k).onSort) (degrees k d) =
      boundedRestriction X (h.trans k) rank d :=
  retainComposite_eq (tableCondition X (Selected.theory W) rank d)
    (tableCondition X (Selected.theory V) (rank ∘ (Selected.namesOfLE k).onSort) (degrees k d))
    (tableCondition X (Selected.theory U) (rank ∘ (Selected.namesOfLE (h.trans k)).onSort)
      (degrees (h.trans k) d)) (restriction_comp X h k)
    (fun A => restriction_degrees k A.obj A.property)
    (fun A => restriction_degrees h A.obj A.property)
    (fun A => restriction_degrees (h.trans k) A.obj A.property)

/-- The original two-step comparison transports along the proven functor equality. -/
theorem boundedRestriction_comp_iso (X : Scheme.{u}) (h : U ≤ V) (k : V ≤ W)
    (rank : Selected.SortName W → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature W)) :
    boundedRestrictionComp X h k rank d = eqToIso (boundedRestriction_comp X h k rank d) :=
  retainComposite_transport (tableCondition X (Selected.theory W) rank d)
    (tableCondition X (Selected.theory V) (rank ∘ (Selected.namesOfLE k).onSort) (degrees k d))
    (tableCondition X (Selected.theory U) (rank ∘ (Selected.namesOfLE (h.trans k)).onSort)
      (degrees (h.trans k) d)) (restriction_comp X h k)
    (fun A => restriction_degrees k A.obj A.property)
    (fun A => restriction_degrees h A.obj A.property)
    (fun A => restriction_degrees (h.trans k) A.obj A.property)

/-- The coefficient change and restriction commute strictly even on bounded tables. -/
theorem boundedRestriction_pullback (h : U ≤ V) (rank : Selected.SortName V → ℕ)
    (d : SheafPolynomialDegreeBounds (Selected.signature V)) (f : Y ⟶ X) :
    boundedRestriction X h rank d ⋙
      boundedPullback (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d) f =
      boundedPullback (Selected.theory V) rank d f ⋙ boundedRestriction Y h rank d :=
  retainSquare_eq (tableCondition X (Selected.theory V) rank d)
    (tableCondition X (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d))
    (tableCondition Y (Selected.theory V) rank d)
    (tableCondition Y (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d))
    (restriction_pullback h f) (fun A => restriction_degrees h A.obj A.property)
    (fun A => pullback_degrees f A.obj A.property)
    (fun A => pullback_degrees f A.obj A.property)
    (fun A => restriction_degrees h A.obj A.property)

/-- The original interchange comparison is exactly the change of endpoints
given by strict commutation, including its inverse. -/
theorem boundedRestriction_pullback_iso (h : U ≤ V) (rank : Selected.SortName V → ℕ)
    (d : SheafPolynomialDegreeBounds (Selected.signature V)) (f : Y ⟶ X) :
    boundedRestrictionChange h rank d f = eqToIso (boundedRestriction_pullback h rank d f) :=
  retainSquare_transport (tableCondition X (Selected.theory V) rank d)
    (tableCondition X (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d))
    (tableCondition Y (Selected.theory V) rank d)
    (tableCondition Y (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d))
    (restriction_pullback h f) (fun A => restriction_degrees h A.obj A.property)
    (fun A => pullback_degrees f A.obj A.property)
    (fun A => pullback_degrees f A.obj A.property)
    (fun A => restriction_degrees h A.obj A.property)

/-- The comparison through two restrictions and a change of coefficients
also has the direct transport, including the change to the final degree labels. -/
theorem boundedRestriction_comp_pullback_iso (h : U ≤ V) (k : V ≤ W)
    (rank : Selected.SortName W → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature W))
    (f : Y ⟶ X) :
    boundedRestrictionCompChange h k rank d f =
      eqToIso ((congrArg (fun H => H ⋙ boundedPullback (Selected.theory U)
        (rank ∘ (Selected.namesOfLE (h.trans k)).onSort) (degrees (h.trans k) d) f)
          (boundedRestriction_comp X h k rank d)).trans
            (boundedRestriction_pullback (h.trans k) rank d f)) := by
  let K := boundedPullback (Selected.theory U)
    (rank ∘ (Selected.namesOfLE (h.trans k)).onSort) (degrees (h.trans k) d) f
  change Functor.isoWhiskerRight (boundedRestrictionComp X h k rank d) K ≪≫
    boundedRestrictionChange (h.trans k) rank d f = _
  rw [boundedRestriction_comp_iso, boundedRestriction_pullback_iso]
  exact transport_paste K _ _

end ModelTable

end

end SHIGURE.Reconstruction.SheafPolynomial
