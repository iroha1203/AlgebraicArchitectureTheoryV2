import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialModelRestrictions

/-! # Composition and coefficient change of bounded free restrictions

## Implementation notes

Theorem 22.2a(3) allows any carrier condition preserved by the named
restriction. Each degree label follows its declaration. We compare the
actual bounded functors by full subcategory inclusion, which retains every
linear comparison and does not require choosing a common rank profile.
-/

universe u

namespace SHIGURE.Reconstruction.Polynomial.ModelTable

open CategoryTheory DeclarationContext PolynomialRealizations

noncomputable section

variable {P : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]

section Identity

variable (R : Type u) [CommRing R] (U : DeclarationContext P)
  (c : (Selected.SortName U → ℕ) → Prop) (d : PrimitiveDegreeBounds (Selected.signature U))

/-- All rank and degree constraints are unchanged by retaining every declaration. -/
theorem boundedRestriction_id :
    boundedRestriction (le_refl U) c c d (fun _ h => h) R =
      𝟭 (tableCondition R (Selected.theory U) c d).FullSubcategory := by
  apply fullSubcategory_ext
  exact congrArg (fun F => (tableCondition R (Selected.theory U) c d).ι ⋙ F)
    (restriction_id R U)

/-- The identity in Part 3 fixes the complete subcategory of eligible models. -/
theorem boundedNativeRestriction_id :
    boundedNativeRestriction (le_refl U) c c d (fun _ h => h) R =
      𝟭 (nativeCondition R (Selected.theory U) c d).FullSubcategory := by
  apply fullSubcategory_ext
  exact congrArg (fun F => (nativeCondition R (Selected.theory U) c d).ι ⋙ F)
    (nativeRestriction_id R U)

end Identity

section Coefficients

variable {R S : Type u} [CommRing R] [CommRing S] {U V : DeclarationContext P}
  (φ : R →+* S) (h : U ≤ V)
  (c : (Selected.SortName V → ℕ) → Prop) (b : (Selected.SortName U → ℕ) → Prop)
  (d : PrimitiveDegreeBounds (Selected.signature V))
  (retained : ∀ r, c r → b (r ∘ (Selected.namesOfLE h).onSort))

/-- Theorem 22.2a(3). Restricting bounded local observations commutes with
arbitrary coefficient changes on all objects and all comparisons. -/
theorem boundedRestriction_coefficients :
    boundedRestriction h c b d retained R ⋙
      boundedCoefficients (Selected.theory U) b (d.restrict (Selected.namesOfLE h)) φ =
    boundedCoefficients (Selected.theory V) c d φ ⋙ boundedRestriction h c b d retained S := by
  apply fullSubcategory_ext
  exact congrArg (fun F => (tableCondition R (Selected.theory V) c d).ι ⋙ F)
    (restriction_coefficients φ h)

/-- The corresponding square for the independently given Part 3 coefficient functor. -/
theorem boundedNativeRestriction_coefficients :
    boundedNativeRestriction h c b d retained R ⋙
      boundedNativeCoefficients (Selected.theory U) b (d.restrict (Selected.namesOfLE h)) φ =
    boundedNativeCoefficients (Selected.theory V) c d φ ⋙
      boundedNativeRestriction h c b d retained S := by
  apply fullSubcategory_ext
  exact congrArg (fun F => (nativeCondition R (Selected.theory V) c d).ι ⋙ F)
    (nativeRestriction_coefficients φ h)

end Coefficients

section Tower

variable (R : Type u) [CommRing R] {U V W : DeclarationContext P} (h : U ≤ V) (k : V ≤ W)
  (c : (Selected.SortName W → ℕ) → Prop) (b : (Selected.SortName V → ℕ) → Prop)
  (a : (Selected.SortName U → ℕ) → Prop) (d : PrimitiveDegreeBounds (Selected.signature W))
  (upper : ∀ r, c r → b (r ∘ (Selected.namesOfLE k).onSort))
  (lower : ∀ r, b r → a (r ∘ (Selected.namesOfLE h).onSort))

/-- Successive eligible restrictions agree with the original restriction
for the composite inclusion, including its inherited numerical caps. -/
theorem boundedRestriction_comp :
    boundedRestriction k c b d upper R ⋙
      boundedRestriction h b a (d.restrict (Selected.namesOfLE k)) lower R =
    boundedRestriction (h.trans k) c a d (fun r hr => lower _ (upper r hr)) R := by
  apply fullSubcategory_ext
  exact congrArg (fun F => (tableCondition R (Selected.theory W) c d).ι ⋙ F)
    (restriction_comp R h k)

/-- The same equality holds for the independent bounded semantic models. -/
theorem boundedNativeRestriction_comp :
    boundedNativeRestriction k c b d upper R ⋙
      boundedNativeRestriction h b a (d.restrict (Selected.namesOfLE k)) lower R =
    boundedNativeRestriction (h.trans k) c a d (fun r hr => lower _ (upper r hr)) R := by
  apply fullSubcategory_ext
  exact congrArg (fun F => (nativeCondition R (Selected.theory W) c d).ι ⋙ F)
    (nativeRestriction_comp R h k)

variable {S : Type u} [CommRing S] (φ : R →+* S)

/-- Restrict twice before changing rings or first change rings and
retain the smallest declaration in one step. The bounded functors agree. -/
theorem boundedRestriction_comp_coefficients :
    (boundedRestriction k c b d upper R ⋙
      boundedRestriction h b a (d.restrict (Selected.namesOfLE k)) lower R) ⋙
        boundedCoefficients (Selected.theory U) a
          (d.restrict (Selected.namesOfLE (h.trans k))) φ =
      boundedCoefficients (Selected.theory W) c d φ ⋙
        boundedRestriction (h.trans k) c a d (fun r hr => lower _ (upper r hr)) S := by
  rw [boundedRestriction_comp]
  exact boundedRestriction_coefficients φ (h.trans k) c a d
    (fun r hr => lower _ (upper r hr))

/-- The same two routes coincide in the Part 3 category at all ranks
admitted by the initial predicate. -/
theorem boundedNativeRestriction_comp_coefficients :
    (boundedNativeRestriction k c b d upper R ⋙
      boundedNativeRestriction h b a (d.restrict (Selected.namesOfLE k)) lower R) ⋙
        boundedNativeCoefficients (Selected.theory U) a
          (d.restrict (Selected.namesOfLE (h.trans k))) φ =
      boundedNativeCoefficients (Selected.theory W) c d φ ⋙
        boundedNativeRestriction (h.trans k) c a d (fun r hr => lower _ (upper r hr)) S := by
  rw [boundedNativeRestriction_comp]
  exact boundedNativeRestriction_coefficients φ (h.trans k) c a d
    (fun r hr => lower _ (upper r hr))

end Tower

end

end SHIGURE.Reconstruction.Polynomial.ModelTable
