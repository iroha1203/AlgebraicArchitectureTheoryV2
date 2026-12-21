import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Based observations as local algebra maps in Proposition 23.3

## Implementation notes

A based tuple is specified by a reduction map to the ground field. An
augmentation automatically identifies the residue field with the given
field as a *k-algebra*. The local ring is the actual localization at
the kernel of evaluation. We show both directions of the comparison
between based tuples and algebra maps and prove locality separately.

Using evaluations only on the polynomial ring would leave the treatment
of denominators implicit. Localizing at the evaluation kernel forces
exactly the inversions supplied by reduction to the chosen point.
-/

noncomputable section
namespace SHIGURE.FiniteArtin

open IsLocalRing MvPolynomial

universe u v

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R] {d : ℕ}

/-- An augmentation is onto since it fixes all scalars. -/
theorem residue_surjective (ρ : R →ₐ[k] k) : Function.Surjective ρ :=
  fun a => ⟨algebraMap k R a, ρ.commutes a⟩

/-- In Proposition 23.3 the kernel of the reduction is the maximal ideal. -/
theorem residue_ker [IsLocalRing R] (ρ : R →ₐ[k] k) :
    RingHom.ker ρ = maximalIdeal R :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ (residue_surjective ρ))

/-- Comparison with the residue field formulation in Proposition 23.3. -/
def residueEquiv [IsLocalRing R] (ρ : R →ₐ[k] k) : (R ⧸ maximalIdeal R) ≃ₐ[k] k :=
  (Ideal.quotientEquivAlgOfEq k (residue_ker ρ).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (residue_surjective ρ))

/-- The residue comparison acts by the prescribed augmentation on representatives. -/
theorem residueEquiv_mk [IsLocalRing R] (ρ : R →ₐ[k] k) (x : R) :
    residueEquiv ρ (Ideal.Quotient.mk _ x) = ρ x := rfl

/-- The point ideal in the free observation ring. -/
def pointIdeal (a : Fin d → k) : Ideal (MvPolynomial (Fin d) k) :=
  RingHom.ker (aeval (R := k) a)

/-- Point evaluation fixes the field, so its kernel is maximal. -/
instance pointIdeal_isMaximal (a : Fin d → k) : (pointIdeal a).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (residue_surjective (aeval a))

/-- Membership in the point ideal is tested by evaluation at the base. -/
theorem mem_pointIdeal (a : Fin d → k) (p : MvPolynomial (Fin d) k) :
    p ∈ pointIdeal a ↔ aeval a p = 0 := RingHom.mem_ker

/-- The local ring `A` of Proposition 23.3. -/
abbrev Stalk (a : Fin d → k) := Localization.AtPrime (pointIdeal a)

/-- The coordinate map from the free ring to its localization at `a`. -/
abbrev atPoint (a : Fin d → k) : MvPolynomial (Fin d) k →ₐ[k] Stalk a :=
  IsScalarTower.toAlgHom k _ _

/-- The maximal ideal of the local ring is the extension of the point ideal. -/
theorem pointIdeal_map (a : Fin d → k) :
    (pointIdeal a).map (atPoint a) = maximalIdeal (Stalk a) :=
  Localization.AtPrime.map_eq_maximalIdeal

/-- Reduction commutes with polynomial evaluation at any pointed tuple. -/
theorem reduce_aeval {a : Fin d → k} (ρ : R →ₐ[k] k) (z : Fin d → R)
    (hz : ∀ i, ρ (z i) = a i) (p : MvPolynomial (Fin d) k) :
    ρ (aeval z p) = aeval a p := by
  have h : ρ.comp (aeval z) = aeval a := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X, hz]
  exact DFunLike.congr_fun h p

/-- Any algebra map into an augmented algebra is local when the domain
is local. Its composite with reduction already has maximal kernel. -/
theorem local_to_augmented {A : Type*} [CommRing A] [Algebra k A] [IsLocalRing A]
    (ρ : R →ₐ[k] k) (g : A →ₐ[k] R) : IsLocalHom g := by
  constructor
  intro x hx
  rw [← notMem_maximalIdeal, ← residue_ker (ρ.comp g)]
  exact (hx.map ρ).ne_zero

/-- The augmentation of the stalk obtained from a based tuple sends every
allowed denominator to a unit of the test algebra. -/
theorem denominator_unit [IsLocalRing R] {a : Fin d → k}
    (ρ : R →ₐ[k] k) (z : Fin d → R) (hz : ∀ i, ρ (z i) = a i)
    (s : (pointIdeal a).primeCompl) : IsUnit (aeval (R := k) z s.val) := by
  rw [← notMem_maximalIdeal, ← residue_ker ρ, RingHom.mem_ker, reduce_aeval ρ z hz]
  exact s.property

/-- The local map attached to a pointed observation in Proposition 23.3. -/
def liftObservation [IsLocalRing R] {a : Fin d → k}
    (ρ : R →ₐ[k] k) (z : Fin d → R) (hz : ∀ i, ρ (z i) = a i) : Stalk a →ₐ[k] R :=
  IsLocalization.liftAlgHom (M := (pointIdeal a).primeCompl) (f := aeval z)
    (denominator_unit ρ z hz)

/-- The local map and the original tuple give the same polynomial evaluation. -/
theorem liftObservation_atPoint [IsLocalRing R] {a : Fin d → k}
    (ρ : R →ₐ[k] k) (z : Fin d → R) (hz : ∀ i, ρ (z i) = a i)
    (p : MvPolynomial (Fin d) k) :
    liftObservation ρ z hz (atPoint a p) = aeval z p :=
  IsLocalization.lift_eq (denominator_unit ρ z hz) p

/-- Reading any local map on the coordinates recovers a tuple over `a`. -/
theorem reduce_atPoint {a : Fin d → k} (ρ : R →ₐ[k] k) (g : Stalk a →ₐ[k] R)
    (i : Fin d) : ρ (g (atPoint a (X i))) = a i := by
  have hm : atPoint a (X i - C (a i)) ∈ maximalIdeal (Stalk a) := by
    rw [← pointIdeal_map]
    apply Ideal.mem_map_of_mem
    rw [mem_pointIdeal, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self_apply, sub_self]
  rw [← residue_ker (ρ.comp g), RingHom.mem_ker, AlgHom.comp_apply, map_sub, map_sub,
    map_sub, sub_eq_zero] at hm
  exact hm.trans ((ρ.comp (g.comp (atPoint a))).commutes (a i))

/-- Based tuples and local algebra maps are in bijection without any
choice of representatives of denominators. -/
def observationEquiv [IsLocalRing R] (a : Fin d → k) (ρ : R →ₐ[k] k) :
    {z : Fin d → R // ∀ i, ρ (z i) = a i} ≃ {g : Stalk a →ₐ[k] R // IsLocalHom g} where
  toFun z := ⟨liftObservation ρ z.val z.property, local_to_augmented ρ _⟩
  invFun g := ⟨fun i => g.val (atPoint a (X i)), reduce_atPoint ρ g.val⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    exact (liftObservation_atPoint ρ z.val z.property (X i)).trans (aeval_X z.val i)
  right_inv g := by
    apply Subtype.ext
    apply IsLocalization.algHom_ext (pointIdeal a).primeCompl
    apply MvPolynomial.algHom_ext
    intro i
    exact (liftObservation_atPoint ρ _ (reduce_atPoint ρ g.val) (X i)).trans (aeval_X _ i)

/-- Local maps to a test of order `r` kill the required power of the
maximal ideal. This is the sufficiency calculation in (23.2). -/
theorem maximalIdeal_pow_le_ker [IsLocalRing R]
    {A : Type*} [CommRing A] [Algebra k A] [IsLocalRing A]
    (ρ : R →ₐ[k] k) (g : A →ₐ[k] R) {s : ℕ} (h : maximalIdeal R ^ s = ⊥) :
    maximalIdeal A ^ s ≤ RingHom.ker g := by
  have him : (maximalIdeal A).map g ≤ maximalIdeal R := by
    rw [Ideal.map_le_iff_le_comap, ← residue_ker ρ, ← residue_ker (ρ.comp g)]
    exact le_rfl
  rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, eq_bot_iff]
  exact (Ideal.pow_right_mono him _).trans h.le

/-- Any permitted denominator has a polynomial inverse modulo each power
of the point ideal. This finite geometric series also handles finite fields. -/
theorem denominator_inverse_mod {a : Fin d → k} (s : MvPolynomial (Fin d) k)
    (hs : s ∉ pointIdeal a) (n : ℕ) :
    ∃ b, 1 - s * b ∈ pointIdeal a ^ n := by
  let c := C (σ := Fin d) (aeval (R := k) a s)⁻¹
  let e := 1 - s * c
  have he : e ∈ pointIdeal a := by
    rw [mem_pointIdeal] at hs ⊢
    simp only [e, c, map_sub, map_one, map_mul, aeval_C, Algebra.algebraMap_self_apply,
      mul_inv_cancel₀ hs, sub_self]
  refine ⟨c * ∑ i ∈ Finset.range n, e ^ i, ?_⟩
  rw [← mul_assoc, mul_comm (s * c), show s * c = 1 - e from (sub_sub_cancel 1 _).symm,
    geom_sum_mul_neg, sub_sub_cancel]
  exact Ideal.pow_mem_pow he n

/-- Localization preserves every order of vanishing at the base. In particular,
a denominator with nonzero value cannot conceal a low-order term. -/
theorem atPoint_mem_pow_iff (a : Fin d → k) (p : MvPolynomial (Fin d) k) (n : ℕ) :
    atPoint a p ∈ maximalIdeal (Stalk a) ^ n ↔ p ∈ pointIdeal a ^ n := by
  rw [← pointIdeal_map, ← Ideal.map_pow]
  refine ⟨?_, Ideal.mem_map_of_mem _⟩
  intro hp
  obtain ⟨s, hs, hsp⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (pointIdeal a).primeCompl (Stalk a) (pointIdeal a ^ n) p).mp hp
  obtain ⟨b, hb⟩ := denominator_inverse_mod (a := a) s hs n
  have h₁ := Ideal.mul_mem_right p _ hb
  have h₂ : s * b * p ∈ pointIdeal a ^ n := by
    rw [mul_right_comm]
    exact Ideal.mul_mem_right _ _ hsp
  simpa only [sub_mul, one_mul, sub_add_cancel] using add_mem h₁ h₂

end SHIGURE.FiniteArtin
