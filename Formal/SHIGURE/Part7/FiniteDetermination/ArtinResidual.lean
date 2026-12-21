import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# A specified nonzero residual at the first failure in Example 23.4

## Implementation notes

The first map is between the actual quotients of ideals. Its target is
the quotient of the submodule `m^ν` by the kernel of its projection to
`A / m^(ν+1)`. We identify both the kernel and the image on representatives.

The image of the quotient of ideals is exactly the kernel of the
surjective square-zero reduction at positive order. The comparison
with the Chapter 12 coefficient map in `ArtinSpecified` uses this
identification on representatives.

An element witnessing failure of ideal inclusion would detect the
order, but would give no linear map on the conormal module. Using the
kernel of the projection allows the representative formula to descend
by the quotient API for linear maps.
-/

noncomputable section
namespace SHIGURE.FiniteArtin.FirstFailure

universe u
variable {A : Type u} [CommRing A] {m J : Ideal A} {ν : ℕ}

/-- For `ν ≥ 1` the square of the top layer dies in the next quotient. -/
theorem square_le (m : Ideal A) (hν : 1 ≤ ν) : (m ^ ν) ^ 2 ≤ m ^ (ν + 1) := by
  rw [pow_two, ← pow_add]
  exact Ideal.pow_le_pow_right (Nat.add_le_add_left hν ν)

/-- The condition making the residual on the conormal module well defined. -/
theorem relation_square_le (hν : 1 ≤ ν) (h : J ≤ m ^ ν) : J ^ 2 ≤ m ^ (ν + 1) :=
  (Ideal.pow_right_mono h 2).trans (square_le m hν)

/-- Restrict the canonical projection to the last ideal power. -/
def layerMap (m : Ideal A) (ν : ℕ) : ↥(m ^ ν) →ₗ[A] A ⧸ m ^ (ν + 1) :=
  (m ^ (ν + 1)).mkQ.comp (m ^ ν).subtype

/-- The discarded representatives are exactly the elements of `m^(ν+1)`. -/
theorem mem_layerMap_ker (x : ↥(m ^ ν)) :
    x ∈ LinearMap.ker (layerMap m ν) ↔ x.val ∈ m ^ (ν + 1) := by
  rw [LinearMap.mem_ker]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- The coefficient module `m^ν / m^(ν+1)` of Example 23.4. -/
abbrev Layer (m : Ideal A) (ν : ℕ) := ↥(m ^ ν) ⧸ LinearMap.ker (layerMap m ν)

/-- Example 23.4. The fixed projection sends each relation to its leading
class and kills all products of relations. -/
def residual (hν : 1 ≤ ν) (h : J ≤ m ^ ν) : J.Cotangent →ₗ[A] Layer m ν :=
  Submodule.mapQ (J • ⊤ : Submodule A J) (LinearMap.ker (layerMap m ν))
    (Submodule.inclusion h) (by
    intro x hx
    apply (mem_layerMap_ker _).mpr
    apply relation_square_le hν h
    apply (J.mem_toCotangent_ker (x := x)).mp
    rwa [Ideal.toCotangent, Submodule.ker_mkQ])

/-- The concrete coefficient of the residual of a representative is
its class in the prescribed upper quotient. -/
theorem residual_mk (hν : 1 ≤ ν) (h : J ≤ m ^ ν) (x : J) :
    ((layerMap m ν).quotKerEquivRange (residual hν h (J.toCotangent x))).val =
      Ideal.Quotient.mk (m ^ (ν + 1)) x.val := rfl

/-- Example 23.4. A relation outside the next power yields a nonzero
residual of the prescribed lift on `J / J²`. -/
theorem residual_ne_zero (hν : 1 ≤ ν) (h : J ≤ m ^ ν) (hf : ¬ J ≤ m ^ (ν + 1)) :
    residual hν h ≠ 0 := by
  intro hz
  apply hf
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← residual_mk hν h ⟨x, hx⟩, hz, LinearMap.zero_apply]
  exact congrArg Subtype.val (map_zero (layerMap m ν).quotKerEquivRange)

variable (k : Type u) [CommRing k] [Algebra k A]

/-- The Chapter 12 reduction is the quotient transition at the chosen order. -/
def transition (m : Ideal A) (ν : ℕ) : A ⧸ m ^ (ν + 1) →ₐ[k] A ⧸ m ^ ν :=
  Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (Nat.le_succ ν))

/-- On representatives the transition retains the given ambient element. -/
theorem transition_mk (m : Ideal A) (ν : ℕ) (x : A) :
    transition k m ν (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

/-- The transition in Example 23.4 is surjective. -/
theorem transition_surjective (m : Ideal A) (ν : ℕ) :
    Function.Surjective (transition k m ν) :=
  Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ ν))

/-- The image of the last layer is the entire kernel of the reduction. -/
theorem layerMap_range_iff (x : A ⧸ m ^ (ν + 1)) :
    x ∈ LinearMap.range (layerMap m ν) ↔ x ∈ RingHom.ker (transition k m ν) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr y.property
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact fun hx => ⟨⟨x, Ideal.Quotient.eq_zero_iff_mem.mp hx⟩, rfl⟩

/-- Identify the coefficient quotient with the kernel as an ambient
module, retaining the same classes of representatives. -/
def layerKernelEquiv (m : Ideal A) (ν : ℕ) :
    Layer m ν ≃ₗ[A] (RingHom.ker (transition k m ν)).restrictScalars A :=
  (layerMap m ν).quotKerEquivRange.trans
    (LinearEquiv.ofEq _ _ (by
      ext x
      exact layerMap_range_iff k x))

/-- The top layer class of a relation maps to the same quotient element. -/
theorem layerKernelEquiv_residual (hν : 1 ≤ ν) (h : J ≤ m ^ ν) (x : J) :
    (layerKernelEquiv k m ν (residual hν h (J.toCotangent x))).val =
      Ideal.Quotient.mk (m ^ (ν + 1)) x.val := rfl

/-- Setting 12.1 applies to this transition for every positive order. -/
theorem transition_square (m : Ideal A) (hν : 1 ≤ ν) :
    RingHom.ker (transition k m ν) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨x, rfl⟩ := (layerMap_range_iff k _).mpr hx
  obtain ⟨y, rfl⟩ := (layerMap_range_iff k _).mpr hy
  change Ideal.Quotient.mk (m ^ (ν + 1)) x.val * Ideal.Quotient.mk (m ^ (ν + 1)) y.val = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  apply square_le m hν
  rw [pow_two]
  exact Ideal.mul_mem_mul x.property y.property

end SHIGURE.FiniteArtin.FirstFailure
