import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalCoordinates
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalDomain
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalRigidity

/-! # Polynomial local rings and quotients of regular local rings (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing MvPolynomial
variable {k ι : Type*} [Field k] [Finite ι] (x : ι → k)

/-- The coordinate differences generate the maximal ideal of the local ring. -/
theorem local_generators (R : Type*) [CommRing R] [IsLocalRing R] [Algebra (MvPolynomial ι k) R]
    [IsLocalization.AtPrime R (pointIdeal x)] :
    ∃ s : Finset R, s.card ≤ Nat.card ι ∧ Ideal.span (s : Set R) = maximalIdeal R := by
  classical
  letI := Fintype.ofFinite ι
  let v := fun i => (X i - C (x i) : MvPolynomial ι k)
  refine ⟨Finset.univ.image (algebraMap _ R ∘ v), ?_, ?_⟩
  · exact Finset.card_image_le.trans (by rw [Finset.card_univ, Nat.card_eq_fintype_card])
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp, ← Ideal.map_span,
      show Ideal.span (Set.range v) = pointIdeal x from point_span x]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal (pointIdeal x) R

/-- Regularity of the ambient local ring at a rational point, via its
cotangent dimension and the height of the evaluation ideal. -/
theorem polynomial_local_regular (R : Type*) [CommRing R] [IsLocalRing R]
    [Algebra (MvPolynomial ι k) R] [IsLocalization.AtPrime R (pointIdeal x)] :
    ↑(Module.finrank (ResidueField R) (CotangentSpace R)) = ringKrullDim R := by
  letI := IsLocalization.isNoetherianRing (pointIdeal x).primeCompl R inferInstance
  obtain ⟨s, hs, hgen⟩ := local_generators x R
  apply le_antisymm _ dimension_le_cotangent
  rw [local_dimension x R]
  exact Nat.cast_le.mpr ((cotangent_le_generators hgen).trans hs)

/-- A surjection from a regular local ring onto a ring of the same
dimension is injective. This applies to the local defining equations in C.2. -/
theorem injective_of_regular {R S : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] (f : R →+* S) (hf : Function.Surjective f)
    (h : ↑(Module.finrank (ResidueField R) (CotangentSpace R)) = ringKrullDim R)
    (hd : ringKrullDim S = ringKrullDim R) : Function.Injective f := by
  letI := domain_of_regular h
  exact injective_of_dimension f hf h.ge (h.trans hd.symm).le

end SHIGURE.RationalPoint
