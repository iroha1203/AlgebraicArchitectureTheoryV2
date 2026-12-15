import Formal.SHIGURE.Part4.HomologicalFoundations.RationalHeight
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # A local polynomial presentation at a rational point (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing MvPolynomial
universe u v
variable (k : Type u) [Field k] (S : Type v) [CommRing S] [IsLocalRing S] [Algebra k S]

omit [IsLocalRing S] in
/-- Fractions of polynomials in finitely many elements exhaust an
essentially finite type algebra. The denominator need only be a unit in S. -/
theorem fraction_generators [Algebra.EssFiniteType k S] :
    ∃ σ : Finset S, ∀ s : S, ∃ p q : MvPolynomial (↥σ) k,
      IsUnit (aeval (Subtype.val : σ → S) q) ∧
      s * aeval (Subtype.val : σ → S) q = aeval (Subtype.val : σ → S) p := by
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k S).mp inferInstance
  refine ⟨σ, fun s => ?_⟩
  obtain ⟨t, ht, hu, hst⟩ := hσ s
  rw [Algebra.adjoin_eq_range] at ht hst
  obtain ⟨q, rfl⟩ := ht
  obtain ⟨p, hp⟩ := hst
  exact ⟨p, q, hu, hp.symm⟩

/-- For any finite list of local generators, reduction in the residue field
is ordinary evaluation at their coordinates. -/
theorem residue_coordinates {ι : Type*} (v : ι → S)
    (hr : Function.Bijective (algebraMap k (ResidueField S))) :
    ∃ x : ι → k, ∀ p : MvPolynomial ι k,
      (aeval v p ∈ maximalIdeal S ↔ p ∈ pointIdeal x) := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k (ResidueField S)) hr
  let f : S →ₐ[k] ResidueField S := IsScalarTower.toAlgHom k S _
  let x : ι → k := fun i => e.symm (f (v i))
  have he : f.comp (aeval v) = e.toAlgHom.comp (aeval x) := by
    apply algHom_ext
    intro i
    simp [x]
  refine ⟨x, fun p => ?_⟩
  rw [← residue_eq_zero_iff]
  change f.comp (aeval v) p = 0 ↔ aeval x p = 0
  rw [he, AlgHom.comp_apply]
  exact map_eq_zero_iff _ e.injective

/-- The polynomial local ring at the residue coordinates surjects onto S.
The number of variables and the point both come from the local algebra. -/
theorem exists_local_presentation [Algebra.EssFiniteType k S]
    (hr : Function.Bijective (algebraMap k (ResidueField S))) :
    ∃ (σ : Finset S) (x : σ → k) (f : Localization.AtPrime (pointIdeal x) →ₐ[k] S),
      Function.Surjective f := by
  obtain ⟨σ, hσ⟩ := fraction_generators k S
  let v : σ → S := Subtype.val
  let a := aeval (R := k) v
  obtain ⟨x, hx⟩ := residue_coordinates k S v hr
  have hu : ∀ y : (pointIdeal x).primeCompl, IsUnit (a y) := by
    intro y
    by_contra hn
    exact y.2 ((hx y).mp hn)
  let P := Localization.AtPrime (pointIdeal x)
  let f : P →ₐ[k] S := IsLocalization.liftAlgHom (f := a) hu
  refine ⟨σ, x, f, fun s => ?_⟩
  obtain ⟨p, q, hq, hp⟩ := hσ s
  let d : (pointIdeal x).primeCompl := ⟨q, fun h => (hx q).mpr h hq⟩
  refine ⟨IsLocalization.mk' P p d, ?_⟩
  apply hq.mul_right_cancel
  have he (r : MvPolynomial σ k) : f (algebraMap _ P r) = a r :=
    IsLocalization.lift_eq (g := a.toRingHom) hu _
  change f _ * a d = s * a q
  rw [← he d, ← map_mul, IsLocalization.mk'_spec, he, he]
  exact hp.symm

end SHIGURE.RationalPoint
