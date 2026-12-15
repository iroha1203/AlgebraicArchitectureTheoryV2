import Formal.SHIGURE.Part4.HomologicalFoundations.StalkSmooth

/-! # Applying the smooth locus criterion to sections and to Spec ℚ -/

noncomputable section
namespace SHIGURE.RationalPoint
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u

/-- A section over the base field gives rational points in the residue
field formulation. The composite on residue fields is an isomorphism
and the second map is injective as a map of fields. -/
theorem section_rational {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (s : Spec (CommRingCat.of k) ⟶ X)
    (hs : s ≫ f = 𝟙 _) (y : Spec (CommRingCat.of k)) :
    Function.Bijective (f.residueFieldMap (s y)).hom := by
  have h : Function.Bijective ((s ≫ f).residueFieldMap y).hom := by
    rw [hs, Scheme.residueFieldMap_id]
    exact Function.bijective_id
  rw [Scheme.residueFieldMap_comp] at h
  refine ⟨(f.residueFieldMap (s y)).hom.injective, fun z => ?_⟩
  obtain ⟨a, ha⟩ := h.2 ((s.residueFieldMap y).hom z)
  exact ⟨a, (s.residueFieldMap y).hom.injective ha⟩

/-- At any point of the spectrum of the rationals, use smoothness of the
identity to recover regularity with the base field as scalars. -/
theorem rational_spectrum_regular (y : Spec (CommRingCat.of ℚ)) :
    let f := 𝟙 (Spec (CommRingCat.of ℚ))
    let V := CotangentSpace ((Spec (CommRingCat.of ℚ)).presheaf.stalk y)
    letI := Module.compHom V (pointFieldEquiv f y (section_rational f f (Category.id_comp f) y)).toRingHom
    ↑(Module.finrank ℚ V) = ringKrullDim ((Spec (CommRingCat.of ℚ)).presheaf.stalk y) := by
  let f := 𝟙 (Spec (CommRingCat.of ℚ))
  apply (smooth_iff_regular f y (section_rational f f (Category.id_comp f) y)).mp
  rw [Scheme.Hom.smoothLocus_eq_top]
  trivial

end SHIGURE.RationalPoint
