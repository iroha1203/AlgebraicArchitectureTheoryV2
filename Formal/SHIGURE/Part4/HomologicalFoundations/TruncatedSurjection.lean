import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedFace

/-!
# Lifting a relation to a normalized one-form (C.1)

The underlying polynomial resolution is exact. Lift a representative of
the relation to a normalized polynomial and then differentiate that lift.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory Simplicial PolynomialResolution
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- A normalized polynomial has a normalized differential. -/
theorem normalized_form (n : ℕ) (y : stage A (n+2))
    (hy : ∀ i : Fin (n+1), polyFace A i.succ y = 0) :
    ∃ x : (full A).X (n+1), incl (forms A) (n+1) x = form A (n+1) y := by
  apply (incl_range (forms A) n _).mpr
  intro i
  rw [face_form, hy, form_zero]

/-- The normalized comparison surjects onto the relation module. -/
theorem toRelation_surjective : Function.Surjective (toRelation A) := by
  intro r
  obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective r
  obtain ⟨y, h₀, h₁⟩ :=
    (augmentation_eq_zero_iff (modules A) (extra A) x.val).mp x.property
  change polyFace A (0 : Fin 2) y = x.val at h₀
  change polyFace A (1 : Fin 2) y = 0 at h₁
  obtain ⟨w, hw⟩ := normalized_form A 0 y (fun i => by
    change Fin 1 at i
    rw [Subsingleton.elim i 0]
    exact h₁)
  refine ⟨w, ?_⟩
  change difference A (incl (forms A) 1 w) = _
  rw [hw, difference_form]
  apply congrArg (Algebra.Extension.Cotangent.mk (P := presentation A 0))
  apply Subtype.ext
  change polyFace A (0 : Fin 2) y - polyFace A (1 : Fin 2) y = x.val
  rw [h₀, h₁, sub_zero]

/-- A polynomial killed by both faces has a differential which is a
boundary in the normalized complex of forms. -/
theorem form_boundary (y : stage A 2) (h₀ : polyFace A (0 : Fin 2) y = 0)
    (h₁ : polyFace A (1 : Fin 2) y = 0) :
    ∃ z : (full A).X 2, incl (forms A) 1 ((full A).d 2 1 z) = form A 1 y := by
  have hy : ∀ i : Fin 2, polyFace A i y = 0 := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  obtain ⟨v, hv, hv'⟩ :=
    (all_faces_eq_zero_iff (modules A) (extra A) 0 y).mp hy
  obtain ⟨z, hz⟩ := normalized_form A 1 v hv'
  refine ⟨z, (ConcreteCategory.congr_hom (incl_d (forms A) 1) z).trans ?_⟩
  change (forms A).δ (0 : Fin 3) (incl (forms A) 2 z) = _
  change polyFace A (0 : Fin 3) v = y at hv
  rw [hz, face_form, hv]

end SHIGURE.Cotangent
