import Mathlib.Algebra.Colimit.Ring
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The infinite system of square roots in Example 23.5

## Implementation notes

At each finite stage the indeterminate is the last root. Substitution
of a power of the next indeterminate defines every transition, including
the composites. We take the ring direct limit and use the common image
of the constants to make it a `k`-algebra.

Two descriptions are useful. Every pair of elements can be written at
a common finite stage, where cancellation is available. Conversely, maps
from the limit to any algebra correspond to complete sequences satisfying
the original square relations, including in the presence of nilpotents.

An abstract algebra carrying a chosen root sequence might satisfy extra
relations. The direct limit construction proves the required universal
property and injectivity of the stage maps for the specified presentation.
-/

noncomputable section
namespace SHIGURE.InfiniteRoots

open Polynomial

universe u v
variable (k : Type u) [Field k]

/-- The arrow from `k[tᵢ]` to `k[tⱼ]` substitutes `tⱼ^(2^(j-i))`. -/
def changeStage (i j : ℕ) (_ : i ≤ j) : k[X] →+* k[X] :=
  (expand k (2 ^ (j - i))).toRingHom

/-- The transition for one step is precisely the squaring substitution. -/
theorem changeStage_succ (i : ℕ) : changeStage k i (i + 1) (Nat.le_succ i) X = X ^ 2 := by
  change expand k (2 ^ (i + 1 - i)) X = _
  rw [Nat.add_sub_cancel_left, pow_one, expand_X]

/-- All specified transitions are injective, over fields of any characteristic. -/
theorem changeStage_injective (i j : ℕ) (h : i ≤ j) :
    Function.Injective (changeStage k i j h) :=
  expand_injective (Nat.pow_pos (by decide : 0 < 2))

/-- The powers of two give the identities and composition of the directed system. -/
instance directed : DirectedSystem (fun _ : ℕ => k[X])
    (fun i j h => changeStage k i j h) where
  map_self {i} p := by
    change expand k (2 ^ (i - i)) p = p
    rw [Nat.sub_self, pow_zero, expand_one]
  map_map {l j i} hij hjl p := by
    change expand k (2 ^ (l - j)) (expand k (2 ^ (j - i)) p) =
      expand k (2 ^ (l - i)) p
    rw [expand_expand, ← pow_add, show l - j + (j - i) = l - i by omega]

/-- The ring `B∞` in Example 23.5, with its actual directed system. -/
abbrev Limit := Ring.DirectLimit (fun _ : ℕ => k[X]) (fun i j h => changeStage k i j h)

/-- Canonical ring homomorphism from the stage with last indeterminate `tᵢ`. -/
def leg (i : ℕ) : k[X] →+* Limit k :=
  Ring.DirectLimit.of (fun _ : ℕ => k[X]) (fun i j h => changeStage k i j h) i

/-- Changing the representative at a finite stage preserves the direct limit element. -/
theorem leg_change {i j : ℕ} (h : i ≤ j) (p : k[X]) :
    leg k j (changeStage k i j h p) = leg k i p :=
  Ring.DirectLimit.of_f (G := fun _ : ℕ => k[X]) (f := fun a b h => changeStage k a b h) h p

/-- Each stage embeds, by injectivity of all the transitions. -/
theorem leg_injective (i : ℕ) : Function.Injective (leg k i) :=
  Ring.DirectLimit.of_injective (changeStage k) (changeStage_injective k) i

/-- The image of the coefficients in the first stage acts on the direct limit. -/
instance algebra : Algebra k (Limit k) :=
  ((leg k 0).comp C).toAlgebra

/-- The scalar structure is the same at every stage. -/
theorem leg_C (i : ℕ) (c : k) : leg k i (C c) = algebraMap k (Limit k) c := by
  have he := leg_change k (Nat.zero_le i) (C c)
  change leg k i (expand k (2 ^ (i - 0)) (C c)) = _ at he
  rw [expand_C] at he
  exact he

/-- The inclusion of each polynomial ring as a coefficient algebra. -/
def stage (i : ℕ) : k[X] →ₐ[k] Limit k :=
  { leg k i with commutes' := leg_C k i }

/-- Every element comes from a finite stage. -/
theorem exists_stage (x : Limit k) : ∃ i p, stage k i p = x :=
  Ring.DirectLimit.exists_of x

/-- Write two representatives in one polynomial ring, even when they
were originally supplied at different stages. -/
theorem common_stage (x y : Limit k) :
    ∃ i p q, leg k i p = x ∧ leg k i q = y := by
  obtain ⟨i, p, rfl⟩ := exists_stage k x
  obtain ⟨j, q, rfl⟩ := exists_stage k y
  exact ⟨max i j, _, _, leg_change k (le_max_left i j) p, leg_change k (le_max_right i j) q⟩

/-- The direct limit is a domain. At a common stage the product is zero
already in the polynomial ring, by injectivity of the stage map. -/
instance domain : IsDomain (Limit k) := by
  haveI : Nontrivial (Limit k) := (leg_injective k 0).nontrivial
  haveI : NoZeroDivisors (Limit k) := by
    constructor
    intro x y h
    obtain ⟨i, p, q, rfl, rfl⟩ := common_stage k x y
    rw [← map_mul] at h
    rcases mul_eq_zero.mp (leg_injective k i (h.trans (map_zero _).symm)) with hp | hq
    · exact Or.inl (hp ▸ map_zero _)
    · exact Or.inr (hq ▸ map_zero _)
  exact NoZeroDivisors.to_isDomain (Limit k)

/-- The primitive quantity in the unlocalized algebra. -/
def coordinate (i : ℕ) : Limit k := stage k i X

/-- Each primitive quantity is nonzero in the direct limit. -/
theorem coordinate_ne_zero (i : ℕ) : coordinate k i ≠ 0 :=
  fun h => X_ne_zero (leg_injective k i (h.trans (map_zero _).symm))

/-- Formula for a primitive quantity at any later stage in Example 23.5. -/
theorem coordinate_at {i j : ℕ} (h : i ≤ j) :
    coordinate k i = stage k j (X ^ (2 ^ (j - i))) := by
  have he := leg_change k h X
  change leg k j (expand k (2 ^ (j - i)) X) = _ at he
  rw [expand_X] at he
  exact he.symm

/-- The primitive equations hold in the actual colimit. -/
theorem coordinate_square (i : ℕ) : coordinate k i = coordinate k (i + 1) ^ 2 := by
  rw [coordinate_at k (Nat.le_succ i), show i.succ - i = 1 by omega, pow_one, map_pow]
  rfl

variable {R : Type v} [CommRing R] [Algebra k R]

/-- Iteration of the primitive equations at all finite stages. -/
theorem iterate {D : Type*} [Monoid D] {z : ℕ → D} (hz : ∀ i, z i = z (i + 1) ^ 2)
    (i r : ℕ) : z i = z (i + r) ^ (2 ^ r) := by
  induction r with
  | zero => rw [pow_zero, pow_one, Nat.add_zero]
  | succ r ih =>
    calc
      z i = (z (i + r + 1) ^ 2) ^ (2 ^ r) := ih.trans (congrArg (· ^ (2 ^ r)) (hz (i + r)))
      _ = z (i + (r + 1)) ^ (2 ^ (r + 1)) := by
        rw [← pow_mul, pow_succ' (2 : ℕ), Nat.add_assoc i r 1]

/-- Evaluation at compatible values commutes with every transition. -/
theorem stage_evaluation {z : ℕ → R} (hz : ∀ i, z i = z (i + 1) ^ 2)
    (i j : ℕ) (h : i ≤ j) (p : k[X]) : aeval (z j) (changeStage k i j h p) = aeval (z i) p := by
  change aeval (z j) (expand k (2 ^ (j - i)) p) = aeval (z i) p
  have he := iterate hz i (j - i)
  rw [Nat.add_sub_of_le h] at he
  rw [expand_aeval, ← he]

/-- The universal map defined by any sequence satisfying the primitive equations. -/
def evaluate (z : ℕ → R) (hz : ∀ i, z i = z (i + 1) ^ 2) : Limit k →ₐ[k] R where
  toRingHom := Ring.DirectLimit.lift (fun _ : ℕ => k[X]) (fun i j h => changeStage k i j h)
    R (fun i => (aeval (z i)).toRingHom) (stage_evaluation k hz)
  commutes' c := by
    exact (Ring.DirectLimit.lift_of (G := fun _ : ℕ => k[X])
      (f := fun a b h => changeStage k a b h) R (fun j => (aeval (z j)).toRingHom)
        (stage_evaluation k hz) 0 (C c)).trans (aeval_C (z 0) c)

/-- The universal map is ordinary evaluation on every finite representative. -/
theorem evaluate_stage (z : ℕ → R) (hz : ∀ i, z i = z (i + 1) ^ 2)
    (i : ℕ) (p : k[X]) : evaluate k z hz (stage k i p) = aeval (z i) p :=
  Ring.DirectLimit.lift_of (G := fun _ : ℕ => k[X]) (f := fun a b h => changeStage k a b h)
    R (fun j => (aeval (z j)).toRingHom) (stage_evaluation k hz) i p

/-- Maps from the direct limit are determined by all the primitive values. -/
@[ext] theorem hom_ext {f g : Limit k →ₐ[k] R}
    (h : ∀ i, f (coordinate k i) = g (coordinate k i)) : f = g := by
  apply AlgHom.ext
  intro x
  obtain ⟨i, p, rfl⟩ := exists_stage k x
  have he : f.comp (stage k i) = g.comp (stage k i) := Polynomial.algHom_ext (h i)
  exact DFunLike.congr_fun he p

/-- The colimit realizes precisely the given infinite polynomial presentation. -/
def presentationEquiv (R : Type v) [CommRing R] [Algebra k R] :
    (Limit k →ₐ[k] R) ≃ {z : ℕ → R // ∀ i, z i = z (i + 1) ^ 2} where
  toFun f := ⟨fun i => f (coordinate k i), fun i =>
    (congrArg f (coordinate_square k i)).trans (map_pow f _ _)⟩
  invFun z := evaluate k z.val z.property
  left_inv f := by
    apply hom_ext
    intro i
    exact (evaluate_stage k _ _ i X).trans (aeval_X _)
  right_inv z := by
    apply Subtype.ext
    funext i
    exact (evaluate_stage k _ _ i X).trans (aeval_X _)

/-- The common origin, obtained from the identically zero sequence. -/
def origin : Limit k →ₐ[k] k := evaluate k 0 (fun _ => (zero_pow two_ne_zero).symm)

/-- On any finite stage the origin reads the constant coefficient. -/
theorem origin_stage (i : ℕ) (p : k[X]) : origin k (stage k i p) = p.coeff 0 :=
  (evaluate_stage k _ _ i p).trans (coeff_zero_eq_aeval_zero p).symm

/-- The origin kills every primitive quantity. -/
theorem origin_coordinate (i : ℕ) : origin k (coordinate k i) = 0 := by
  rw [coordinate, origin_stage, coeff_X_zero]

/-- The ideal `𝔪 = (t₀,t₁,…)` before localization. -/
def originIdeal : Ideal (Limit k) := Ideal.span (Set.range (coordinate k))

/-- The listed primitive quantities generate the entire kernel of the origin. -/
theorem origin_ker : RingHom.ker (origin k) = originIdeal k := by
  apply le_antisymm
  · intro x hx
    obtain ⟨i, p, rfl⟩ := exists_stage k x
    rw [RingHom.mem_ker, origin_stage] at hx
    obtain ⟨q, rfl⟩ := X_dvd_iff.mpr hx
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [originIdeal, Ideal.span_le, Set.range_subset_iff]
    exact fun i => origin_coordinate k i

/-- The origin is a rational point of the colimit algebra. -/
instance originIdeal_maximal : (originIdeal k).IsMaximal := by
  rw [← origin_ker]
  exact RingHom.ker_isMaximal_of_surjective _ (fun c =>
    ⟨algebraMap k (Limit k) c, (origin k).commutes c⟩)

end SHIGURE.InfiniteRoots
