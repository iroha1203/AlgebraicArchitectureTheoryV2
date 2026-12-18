import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalAugmentation

/-! # The signed cokernel of the complex at the origin in Proposition 13.7

Proposition 13.7(4). Transport exactness of the dyadic resolution through the
signed change of basis. No additional exactness is assumed at the point.
-/

noncomputable section
namespace SHIGURE.Universal.Resolution
open CategoryTheory Dyadic

/-- In the change coordinates of Proposition 13.7, the chain isomorphism
negates the whole finitely supported vector before evaluating fractions. -/
theorem augment_inv (x : F ℤ) :
    augment.hom ((changesIso ℤ).inv x) = fraction (-x) := by
  change fraction ((SingleCone.zero resolution.f).inv
    (iso.hom.f 0 ((changesIso ℤ).inv x))) = _
  rw [change_map]

/-- A preimage for the signed augmentation in Proposition 13.7 is obtained
by negating any preimage in the dyadic resolution. -/
theorem augment_surjective : Function.Surjective augment.hom := by
  intro y
  obtain ⟨x, hx⟩ := Dyadic.onto y
  refine ⟨(changesIso ℤ).inv (-x), ?_⟩
  rw [augment_inv, neg_neg, hx]

/-- The kernel of the specified augmentation in Proposition 13.7 is exactly
the image of the differential at the origin, whose matrix is `-b`. -/
theorem augment_exact : Function.Exact ((K ℤ).d (-1) 0).hom augment.hom := by
  rw [K_d]
  intro x
  constructor
  · intro hx
    let z : F ℤ := (changesIso ℤ).hom x
    have hz : (changesIso ℤ).inv z = x :=
      ConcreteCategory.congr_hom (changesIso ℤ).hom_inv_id x
    rw [← hz, augment_inv] at hx
    obtain ⟨y, hy⟩ := (Dyadic.exact (-z)).mp hx
    refine ⟨(relationsIso ℤ).inv y, ?_⟩
    have h : (relationsIso ℤ).hom ((relationsIso ℤ).inv y) = y :=
      ConcreteCategory.congr_hom (relationsIso ℤ).inv_hom_id y
    change (changesIso ℤ).inv (-(b ℤ ((relationsIso ℤ).hom ((relationsIso ℤ).inv y)))) = x
    rw [h, hy, neg_neg, hz]
  · rintro ⟨y, rfl⟩
    change augment.hom ((changesIso ℤ).inv (-(b ℤ ((relationsIso ℤ).hom y)))) = 0
    rw [augment_inv, neg_neg]
    exact LinearMap.congr_fun fraction_comp ((relationsIso ℤ).hom y)

end SHIGURE.Universal.Resolution
