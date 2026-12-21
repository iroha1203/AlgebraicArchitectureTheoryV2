import Formal.SHIGURE.Part7.FiniteDetermination.RootLocalization
import Formal.SHIGURE.Part7.FiniteDetermination.ArtinLocalization
import Mathlib.RingTheory.Artinian.Ring

/-!
# Equality of all finite Artin tests in Example 23.5

## Implementation notes

The finite-order argument works on every local algebra whose maximal
ideal has the prescribed nilpotence order. Its only condition on a map
is locality. A compatible augmentation over the ground field makes every
algebra homomorphism local and forces the given base point.

The comparison is precomposition with the quotient map. We construct
the inverse by descent and verify naturality. The reduction formulas
exhibit the pointed comparison using the original values `tᵢ`.

A comparison only of the numbers of points would lose the individual
values in a test algebra. The inverse by factorization identifies the
actual homomorphisms and the values of all marked elements.
-/

noncomputable section
namespace SHIGURE.InfiniteRoots

open IsLocalRing FiniteArtin

universe u v w
variable (k : Type u) [Field k]

/-- The base point descends through the additional Law. -/
def afterResidue : After k →ₐ[k] k :=
  Ideal.Quotient.liftₐ (lawIdeal k) (residue k) (by
    change lawIdeal k ≤ RingHom.ker (residue k)
    exact (Ideal.span_singleton_le_iff_mem _).mpr (residue_t k 0))

/-- The two augmentations agree under the quotient comparison. -/
theorem afterResidue_comp : (afterResidue k).comp (impose k) = residue k := rfl

/-- The quotient remains local by surjectivity, and is nontrivial by its augmentation. -/
instance after_isLocalRing : IsLocalRing (After k) := by
  haveI := (afterResidue k).toRingHom.domain_nontrivial
  exact IsLocalRing.of_surjective' (impose k).toRingHom Ideal.Quotient.mk_surjective

/-- The comparison fixing the names is local at the specified point. -/
theorem impose_local : IsLocalHom (impose k) :=
  local_to_augmented (afterResidue k) _

/-- Two reductions to the given field coincide on every element of a
local algebra. In particular there is only one pointed reduction. -/
theorem augmentation_unique {A : Type*} [CommRing A] [IsLocalRing A] [Algebra k A]
    (ρ σ : A →ₐ[k] k) : ρ = σ := by
  apply AlgHom.ext
  intro x
  have h : x - algebraMap k A (σ x) ∈ RingHom.ker σ := by
    rw [RingHom.mem_ker, map_sub, σ.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [residue_ker σ, ← residue_ker ρ, RingHom.mem_ker, map_sub, ρ.commutes,
    Algebra.algebraMap_self_apply, sub_eq_zero] at h
  exact h

variable {R : Type v} [CommRing R] [Algebra k R]

/-- The primitive values determine every algebra map out of the local
ring, since the denominators have already become units. -/
theorem observations_determine {f g : Local k →ₐ[k] R} (h : ∀ i, f (t k i) = g (t k i)) :
    f = g := by
  apply IsLocalization.algHom_ext (originIdeal k).primeCompl
  apply hom_ext k
  exact h

/-- Every observation over an augmented target reduces to the original point. -/
theorem reduction_before (ρ : R →ₐ[k] k) (f : Local k →ₐ[k] R) :
    ρ.comp f = residue k := augmentation_unique k _ _

/-- Every observation of the quotient has the same prescribed reduction. -/
theorem reduction_after (ρ : R →ₐ[k] k) (f : After k →ₐ[k] R) :
    ρ.comp f = afterResidue k := augmentation_unique k _ _

/-- The iterated equation in Example 23.5 holds for every map and every
pair of indices before imposing a test order. -/
theorem map_iterate (f : Local k →ₐ[k] R) (i r : ℕ) :
    f (t k i) = f (t k (i + r)) ^ (2 ^ r) :=
  (congrArg f (iterate (t_square k) i r)).trans (map_pow f _ _)

variable [IsLocalRing R]

/-- The explicit inequality `N ≤ 2^r` annihilates every primitive quantity
under every local map, independently of the index `i`. -/
theorem vanishes_of_order (f : Local k →ₐ[k] R) (hf : IsLocalHom f)
    {N r : ℕ} (hN : maximalIdeal R ^ N = ⊥) (hr : N ≤ 2 ^ r) (i : ℕ) :
    f (t k i) = 0 := by
  have hm : f (t k (i + r)) ∈ maximalIdeal R :=
    fun hu => t_mem k _ (hf.map_nonunit _ hu)
  rw [map_iterate k f i r, ← Ideal.mem_bot, ← hN]
  exact Ideal.pow_le_pow_right hr (Ideal.pow_mem_pow hm _)

/-- The quotient comparison on local maps to a test algebra. -/
def restrict (g : {g : After k →ₐ[k] R // IsLocalHom g}) :
    {f : Local k →ₐ[k] R // IsLocalHom f} :=
  ⟨g.val.comp (impose k), ⟨fun x h => (impose_local k).map_nonunit x
    (g.property.map_nonunit _ h)⟩⟩

omit [IsLocalRing R] in
/-- The descent of a local map through a quotient remains local. -/
theorem factor_local (f : Local k →ₐ[k] R) (hf : IsLocalHom f)
    (h : ∀ x ∈ lawIdeal k, f x = 0) :
    IsLocalHom (Ideal.Quotient.liftₐ (lawIdeal k) f h) := by
  constructor
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (hf.map_nonunit x hx).map (impose k)

/-- Example 23.5. At every finite nilpotence order all local tests before
and after the new Law agree via the canonical comparison. -/
def testEquiv {N : ℕ} (hN : maximalIdeal R ^ N = ⊥) :
    {g : After k →ₐ[k] R // IsLocalHom g} ≃ {f : Local k →ₐ[k] R // IsLocalHom f} where
  toFun := restrict k
  invFun f :=
    let h : lawIdeal k ≤ RingHom.ker f.val := (Ideal.span_singleton_le_iff_mem _).mpr
      (vanishes_of_order k f.val f.property hN (Nat.lt_two_pow_self (n := N)).le 0)
    ⟨Ideal.Quotient.liftₐ _ f.val (fun _ hx => h hx), factor_local k f.val f.property (fun _ hx => h hx)⟩
  left_inv g := by
    apply Subtype.ext
    exact Ideal.Quotient.algHom_ext k rfl
  right_inv f := Subtype.ext rfl

/-- The local comparison retains all names, including `t₀`. -/
theorem testEquiv_apply {N : ℕ} (hN : maximalIdeal R ^ N = ⊥)
    (g : {g : After k →ₐ[k] R // IsLocalHom g}) (x : Local k) :
    (testEquiv k hN g).val x = g.val (impose k x) := rfl

/-- The nilpotence exponent in the example exists for every local Artin algebra. -/
theorem artin_order (R : Type v) [CommRing R] [IsLocalRing R] [IsArtinianRing R] :
    ∃ N : ℕ, maximalIdeal R ^ N = ⊥ := by
  rw [← jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
  exact IsArtinianRing.isNilpotent_jacobson_bot

/-- Every local Artin test kills all `tᵢ`, without supplying the order separately. -/
theorem artin_vanishes [IsArtinianRing R] (f : Local k →ₐ[k] R) (hf : IsLocalHom f)
    (i : ℕ) : f (t k i) = 0 := by
  obtain ⟨N, hN⟩ := artin_order R
  exact vanishes_of_order k f hf hN (Nat.lt_two_pow_self (n := N)).le i

/-- In fact each local Artin observation factors all the way through
the origin. Its values on the whole localization are thereby fixed. -/
theorem artin_factors_origin [IsArtinianRing R] (f : Local k →ₐ[k] R) (hf : IsLocalHom f) :
    f = (Algebra.ofId k R).comp (residue k) := by
  apply observations_determine k
  intro i
  rw [artin_vanishes k f hf, AlgHom.comp_apply, residue_t, map_zero]

/-- The actual comparison on every local Artin test is bijective. -/
theorem artin_bijective (R : Type v) [CommRing R] [Algebra k R] [IsLocalRing R]
    [IsArtinianRing R] : Function.Bijective (restrict k (R := R)) := by
  obtain ⟨_, hN⟩ := artin_order R
  exact (testEquiv k hN).bijective

/-- For an augmented local Artin algebra, all algebra maps are pointed,
so this compares the complete sets of lifts with their specified base values. -/
theorem pointed_bijective [IsArtinianRing R] (ρ : R →ₐ[k] k) :
    Function.Bijective (fun g : After k →ₐ[k] R => g.comp (impose k)) := by
  constructor
  · exact fun _ _ h => Ideal.Quotient.algHom_ext k h
  · intro f
    obtain ⟨g, hg⟩ := (artin_bijective k R).surjective ⟨f, local_to_augmented ρ f⟩
    exact ⟨g.val, congrArg Subtype.val hg⟩

variable {T : Type w} [CommRing T] [Algebra k T]

/-- Postcomposition keeps the local condition on the two types of tests. -/
def postcompose {A : Type u} [CommRing A] [Algebra k A] (q : R →ₐ[k] T)
    (hq : IsLocalHom q) (g : {g : A →ₐ[k] R // IsLocalHom g}) :
    {g : A →ₐ[k] T // IsLocalHom g} :=
  ⟨q.comp g.val, ⟨fun x h => g.property.map_nonunit x (hq.map_nonunit _ h)⟩⟩

/-- The finite-order equivalences are natural under maps of local test
algebras, allowing different nilpotence bounds for the source and target. -/
theorem comparison_natural [IsLocalRing T] {N M : ℕ}
    (hN : maximalIdeal R ^ N = ⊥) (hM : maximalIdeal T ^ M = ⊥)
    (q : R →ₐ[k] T) (hq : IsLocalHom q) (g : {g : After k →ₐ[k] R // IsLocalHom g}) :
    testEquiv k hM (postcompose k q hq g) = postcompose k q hq (testEquiv k hN g) := rfl

end SHIGURE.InfiniteRoots
