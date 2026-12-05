import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Group.Support
import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Product-ring points for Example 7.10(c)

The finite-support ideal is constructed in the actual countable product ring.
Its properness supplies a maximal ideal containing every coordinate idempotent.
Coordinate evaluations give the second family of points. The Boolean product
is universe polymorphic and has an explicit ring equivalence to the original
product of copies of the two-element field.

## Implementation notes

The ideal and point arguments are shared for arbitrary coefficient fields.
Only the Boolean specialization is used by the copying example. No ultrafilter,
maximal-ideal witness or neighborhood conclusion is supplied as extra input.
-/

universe u

noncomputable section
namespace SHIGURE.SemanticChanges.BooleanCopying

/-- The countable product used to construct the points of the example. -/
abbrev ProductRing (K : Type u) := ℕ → K

section CommRing
variable (K : Type u) [CommRing K]

/-- The actual ideal of functions with finite support in the countable product. -/
def finiteSupportIdeal : Ideal (ProductRing K) where
  carrier := {f | (Function.support f).Finite}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    exact (hf.union hg).subset (Function.support_add f g)
  smul_mem' := by
    intro c f hf
    exact hf.subset (Function.support_mul_subset_right c f)

/-- Membership reads exactly the finite support of the original product function. -/
@[simp] theorem mem_finiteSupportIdeal (f : ProductRing K) :
    f ∈ finiteSupportIdeal K ↔ (Function.support f).Finite := Iff.rfl

/-- The product unit has infinite support, so the finite-support ideal is proper. -/
theorem finiteSupportIdeal_ne_top [Nontrivial K] : finiteSupportIdeal K ≠ ⊤ := by
  intro h
  have hone : (1 : ProductRing K) ∈ finiteSupportIdeal K := by rw [h]; trivial
  have hfinite : (Set.univ : Set ℕ).Finite := by
    simpa [Function.support] using (mem_finiteSupportIdeal K 1).mp hone
  exact Set.infinite_univ hfinite

/-- Krull's theorem supplies the maximal ideal required by the original example. -/
theorem exists_maximal_over_finiteSupport [Nontrivial K] :
    ∃ p : Ideal (ProductRing K), p.IsMaximal ∧ finiteSupportIdeal K ≤ p :=
  Ideal.exists_le_maximal (finiteSupportIdeal K) (finiteSupportIdeal_ne_top K)

/-- Choose the actual maximal ideal containing all finite-support functions. -/
def specialIdeal [Nontrivial K] : Ideal (ProductRing K) :=
  Classical.choose (exists_maximal_over_finiteSupport K)

/-- The chosen ideal is maximal by the theorem used to construct it. -/
theorem specialIdeal_isMaximal [Nontrivial K] : (specialIdeal K).IsMaximal :=
  (Classical.choose_spec (exists_maximal_over_finiteSupport K)).1

/-- Every original finite-support function belongs to the chosen maximal ideal. -/
theorem finiteSupportIdeal_le_specialIdeal [Nontrivial K] :
    finiteSupportIdeal K ≤ specialIdeal K :=
  (Classical.choose_spec (exists_maximal_over_finiteSupport K)).2

/-- The maximal ideal gives an actual point of the affine prime spectrum. -/
def specialPrime [Nontrivial K] : PrimeSpectrum (ProductRing K) :=
  ⟨specialIdeal K, (specialIdeal_isMaximal K).isPrime⟩

/-- The special spectrum point retains the maximal ideal from its construction. -/
theorem specialPrime_isMaximal [Nontrivial K] : (specialPrime K).asIdeal.IsMaximal :=
  specialIdeal_isMaximal K

/-- The special point contains the original finite-support ideal. -/
theorem finiteSupportIdeal_le_specialPrime [Nontrivial K] :
    finiteSupportIdeal K ≤ (specialPrime K).asIdeal :=
  finiteSupportIdeal_le_specialIdeal K

/-- The coordinate idempotent is one at its named coordinate and zero elsewhere. -/
def coordinateIdempotent (n : ℕ) : ProductRing K := Pi.single n 1

/-- Read the named coordinate of its original idempotent. -/
@[simp] theorem coordinateIdempotent_same (n : ℕ) :
    coordinateIdempotent K n n = 1 := by simp [coordinateIdempotent]

/-- Every other coordinate of the named idempotent is zero. -/
@[simp] theorem coordinateIdempotent_ne (n m : ℕ) (h : m ≠ n) :
    coordinateIdempotent K n m = 0 := by simp [coordinateIdempotent, h]

/-- The named coordinate element is idempotent in the actual product ring. -/
theorem coordinateIdempotent_idempotent (n : ℕ) :
    IsIdempotentElem (coordinateIdempotent K n) := by
  change coordinateIdempotent K n * coordinateIdempotent K n = coordinateIdempotent K n
  ext m
  by_cases h : m = n
  · subst m; simp
  · simp [coordinateIdempotent_ne K n m h]

/-- Every coordinate idempotent has finite support in the original product. -/
theorem coordinateIdempotent_mem_finiteSupportIdeal (n : ℕ) :
    coordinateIdempotent K n ∈ finiteSupportIdeal K := by
  apply (Set.finite_singleton n).subset
  intro m hm
  change coordinateIdempotent K n m ≠ 0 at hm
  by_cases h : m = n
  · exact Set.mem_singleton_iff.mpr h
  · exact False.elim (hm (coordinateIdempotent_ne K n m h))

/-- All coordinate idempotents vanish at the chosen maximal point. -/
theorem coordinateIdempotent_mem_specialPrime [Nontrivial K] (n : ℕ) :
    coordinateIdempotent K n ∈ (specialPrime K).asIdeal :=
  finiteSupportIdeal_le_specialPrime K (coordinateIdempotent_mem_finiteSupportIdeal K n)

/-- The coordinate evaluation kernel is an actual ideal of the product ring. -/
def coordinateIdeal (m : ℕ) : Ideal (ProductRing K) :=
  RingHom.ker (Pi.evalRingHom (fun _ : ℕ => K) m)

/-- Membership in a coordinate kernel is exactly vanishing of that coordinate. -/
@[simp] theorem mem_coordinateIdeal (m : ℕ) (f : ProductRing K) :
    f ∈ coordinateIdeal K m ↔ f m = 0 := Iff.rfl

end CommRing

section Field
variable (K : Type u) [Field K]

/-- A coordinate kernel is maximal because evaluation onto its coefficient field is surjective. -/
theorem coordinateIdeal_isMaximal (m : ℕ) : (coordinateIdeal K m).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (Pi.evalRingHom (fun _ : ℕ => K) m)
    (fun x => ⟨fun _ => x, rfl⟩)

/-- The coordinate evaluation kernel defines an actual prime spectrum point. -/
def coordinatePrime (m : ℕ) : PrimeSpectrum (ProductRing K) :=
  ⟨coordinateIdeal K m, (coordinateIdeal_isMaximal K m).isPrime⟩

/-- A coordinate prime belongs to a basic open precisely when that coordinate is nonzero. -/
@[simp] theorem coordinatePrime_mem_basicOpen (m : ℕ) (f : ProductRing K) :
    coordinatePrime K m ∈ PrimeSpectrum.basicOpen f ↔ f m ≠ 0 := by
  rw [PrimeSpectrum.mem_basicOpen]
  rfl

/-- Every nonempty basic open containing a point contains an actual coordinate prime. -/
theorem exists_coordinatePrime_in_basicOpen (p : PrimeSpectrum (ProductRing K))
    (f : ProductRing K) (hp : p ∈ PrimeSpectrum.basicOpen f) :
    ∃ m, coordinatePrime K m ∈ PrimeSpectrum.basicOpen f := by
  have hf : f ≠ 0 := by
    intro hzero
    exact (PrimeSpectrum.mem_basicOpen f p).mp hp (by simpa only [hzero] using p.asIdeal.zero_mem)
  have hex : ∃ m, f m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (funext h)
  obtain ⟨m, hm⟩ := hex
  exact ⟨m, (coordinatePrime_mem_basicOpen K m f).mpr hm⟩

end Field

/-- The universe-polymorphic two-element coefficient field of the concrete example. -/
abbrev BooleanField := ULift.{u} (ZMod 2)

/-- The universe-polymorphic presentation of the original product of two-element fields. -/
abbrev BooleanProductRing := ProductRing BooleanField.{u}

/-- Lowering every coefficient recovers the literal original product ring. -/
def booleanProductRingEquiv : BooleanProductRing.{u} ≃+* (ℕ → ZMod 2) :=
  RingEquiv.piCongrRight (fun _ : ℕ => ULift.ringEquiv)

/-- Lowering the product ring reads each original coordinate. -/
@[simp] theorem booleanProductRingEquiv_apply (f : BooleanProductRing.{u}) (n : ℕ) :
    booleanProductRingEquiv f n = (f n).down := rfl

/-- The lifted source labels recover exactly the original natural-number carrier. -/
def naturalLabelsEquiv : ULift.{u} ℕ ≃ ℕ := Equiv.ulift

/-- The lifted target labels recover exactly the original two Boolean labels. -/
def booleanLabelsEquiv : ULift.{u} Bool ≃ Bool := Equiv.ulift

end SHIGURE.SemanticChanges.BooleanCopying
