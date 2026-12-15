import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.KrullDimension.Zero

/-!
# Heights of rational points of affine space (Appendix C.2)

Substituting values for more coordinates gives a strictly increasing
chain of primes. Unassigned coordinates remain independent variables.
-/

noncomputable section
namespace SHIGURE.RationalPoint
open MvPolynomial
variable {k ι : Type*} [Field k] (x : ι → k)

/-- The ideal of a k-rational point. -/
abbrev pointIdeal : Ideal (MvPolynomial ι k) :=
  RingHom.ker (aeval x : MvPolynomial ι k →ₐ[k] k)

/-- Evaluation takes values in a field. -/
instance point_prime : (pointIdeal x).IsPrime :=
  RingHom.ker_isPrime _

section
variable [DecidableEq ι]

/-- Assign the coordinates of x indexed by s, leaving the others free. -/
def substitute (s : Finset ι) : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  aeval fun i => if i ∈ s then C (x i) else X i

/-- Partial evaluation leaves a polynomial coordinate algebra as image. -/
abbrev partialIdeal (s : Finset ι) := RingHom.ker (substitute x s)

/-- The target of partial substitution is a polynomial domain. -/
instance partial_prime (s : Finset ι) : (partialIdeal x s).IsPrime :=
  RingHom.ker_isPrime _

/-- Adding a fresh coordinate strictly enlarges the kernel. -/
theorem partialIdeal_lt (s : Finset ι) {i : ι} (hi : i ∉ s) :
    partialIdeal x s < partialIdeal x (insert i s) := by
  have h : (substitute x (insert i s)).comp (substitute x s) =
      substitute x (insert i s) := by
    apply algHom_ext
    intro j
    by_cases hj : j ∈ s
    · simp [substitute, hj]
    · simp [substitute, hj]
  refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
  · intro f hf
    change substitute x s f = 0 at hf
    change substitute x (insert i s) f = 0
    rw [← h, AlgHom.comp_apply, hf, map_zero]
  · intro he
    have hm : X i - C (x i) ∈ partialIdeal x (insert i s) := by
      simp [partialIdeal, RingHom.mem_ker, substitute]
    have hn : substitute x s (X i - C (x i)) = 0 := he hm
    simp only [substitute, map_sub, aeval_X, hi,
      if_false, aeval_C] at hn
    have ht := congrArg (aeval (R := k) (fun j => x j + 1)) hn
    simp at ht

/-- Completing all assignments kills any partially vanishing polynomial. -/
theorem partialIdeal_le (s : Finset ι) : partialIdeal x s ≤ pointIdeal x := by
  have h : (aeval (R := k) x).comp (substitute x s) = aeval x := by
    apply algHom_ext
    intro i
    by_cases hi : i ∈ s <;> simp [substitute, hi]
  intro f hf
  change substitute x s f = 0 at hf
  change aeval x f = 0
  rw [← h, AlgHom.comp_apply, hf, map_zero]


/-- Each new coordinate contributes one step to the height. -/
theorem card_le_height (s : Finset ι) : (s.card : ℕ∞) ≤ (partialIdeal x s).height := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    refine le_trans (add_le_add_left ih 1) ?_
    rw [Ideal.height_eq_primeHeight, Ideal.height_eq_primeHeight]
    exact Ideal.primeHeight_add_one_le_of_lt (partialIdeal_lt x s hi)

end

/-- The prime of a rational point has height the number of coordinates. -/
theorem point_height [Finite ι] : (pointIdeal x).height = Nat.card ι := by
  classical
  letI := Fintype.ofFinite ι
  apply le_antisymm
  · have h := Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top
      (inferInstance : (pointIdeal x).IsPrime))
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, (show ringKrullDim k = 0 from
      ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance), zero_add] at h
    exact_mod_cast h
  · rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact (card_le_height x _).trans (Ideal.height_mono (partialIdeal_le x _))

/-- The local dimension of affine space at a rational point. -/
theorem local_dimension [Finite ι] (R : Type*) [CommRing R] [Algebra (MvPolynomial ι k) R]
    [IsLocalization.AtPrime R (pointIdeal x)] : ringKrullDim R = Nat.card ι := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (pointIdeal x), point_height]
  exact_mod_cast rfl

end SHIGURE.RationalPoint
