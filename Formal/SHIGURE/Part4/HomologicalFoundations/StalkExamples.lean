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

/-- On the affine line over ℚ the section at zero gives a smooth point
whose cotangent space over ℚ and local ring both have dimension one. -/
theorem affine_line_origin :
    let P := MvPolynomial Unit ℚ
    let f := Spec.map (CommRingCat.ofHom (algebraMap ℚ P))
    let s := Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval (R := ℚ) (fun _ : Unit => (0 : ℚ))).toRingHom)
    let y : Spec (CommRingCat.of ℚ) := ⟨⊥, inferInstance⟩
    let S := (Spec (CommRingCat.of P)).presheaf.stalk (s y)
    ∃ hr : Function.Bijective (f.residueFieldMap (s y)).hom,
      letI := Module.compHom (CotangentSpace S) (pointFieldEquiv f (s y) hr).toRingHom
      Module.finrank ℚ (CotangentSpace S) = 1 ∧ ringKrullDim S = 1 := by
  intro P f s y S
  have hs : s ≫ f = 𝟙 _ := by
    unfold f s
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact (MvPolynomial.aeval (R := ℚ) (fun _ : Unit => (0 : ℚ))).commutes a
  have hr := section_rational f s hs y
  have hf : Smooth f := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.smooth_algebraMap.mpr (show Algebra.Smooth ℚ P from ⟨inferInstance, inferInstance⟩)
  have hdim : ringKrullDim S = 1 := by
    letI : Algebra P S :=
      inferInstanceAs (Algebra P ((Spec.structureSheaf P).presheaf.stalk (s y)))
    letI : IsLocalization.AtPrime S (pointIdeal (fun _ : Unit => (0 : ℚ))) :=
      inferInstanceAs (IsLocalization.AtPrime
        ((Spec.structureSheaf P).presheaf.stalk (s y)) (s y).asIdeal)
    simpa using local_dimension (fun _ : Unit => (0 : ℚ)) S
  refine ⟨hr, ?_⟩
  letI := Module.compHom (CotangentSpace S) (pointFieldEquiv f (s y) hr).toRingHom
  have he := (smooth_iff_regular f (s y) hr).mp (by rw [f.smoothLocus_eq_top]; trivial)
  rw [show ringKrullDim S = 1 from hdim] at he
  exact ⟨by exact_mod_cast he, hdim⟩

end SHIGURE.RationalPoint
