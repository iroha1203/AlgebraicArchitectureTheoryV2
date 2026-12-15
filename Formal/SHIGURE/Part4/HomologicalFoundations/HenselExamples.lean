import Formal.SHIGURE.Part4.HomologicalFoundations.HenselSystems
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Linarith

/-!
# Tests for multivariate Hensel lifting (Appendix C.9, Lemma C.12)

Implementation notes. The negative example embeds a localization in the
rationals to rule out any lift of a particular simple residue root.
-/

noncomputable section
namespace SHIGURE.SimpleRoot

open MvPolynomial IsLocalRing Matrix
universe u
variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Positive test for C.12. A field has no nonzero residual error. -/
theorem field_hensel (K : Type u) [Field K] : Hensel K := by
  rw [hensel_iff]
  intro n F a h _
  exact ⟨a, rfl, funext fun i => by
    simpa only [(maximalIdeal K).eq_bot_of_prime, Ideal.mem_bot] using h i⟩

/-- C.12 applies to a genuinely simple linear system even at size one. -/
theorem linear_lift (h : Hensel R) (t : R) :
    ∃ a : Fin 1 → R, residue R ∘ a = residue R ∘ (fun _ => t) ∧
      value (fun _ => X 0 - C t) a = 0 := by
  apply (hensel_iff R).mp h
  · intro i
    simp [value]
  · rw [Matrix.det_fin_one]
    simp

/-- A singular residual root need not have a unique lift. This test uses a
nonzero element of the maximal ideal and the zero polynomial. -/
theorem singular_distinct (t : R) (ht : t ∈ maximalIdeal R) (hne : t ≠ 0) :
    ∃ a b : Fin 1 → R, a ≠ b ∧ residue R ∘ a = residue R ∘ b ∧
      value (fun _ => (0 : MvPolynomial (Fin 1) R)) a = 0 ∧
      value (fun _ => (0 : MvPolynomial (Fin 1) R)) b = 0 ∧
      (jacobian (fun _ => (0 : MvPolynomial (Fin 1) R)) a).det = 0 := by
  refine ⟨fun _ => t, 0, fun e => hne (congrFun e 0), ?_, ?_, ?_, ?_⟩
  · exact funext fun i => ((residue_eq_zero_iff t).mpr ht).trans (map_zero _).symm
  · ext i; simp [value]
  · ext i; simp [value]
  · rw [Matrix.det_fin_one]; simp

/-- Failure at the local ring of the integers at 2. The polynomial
X²+X+2 has a simple root at zero modulo 2 and no rational root. -/
theorem not_hensel_at_two (P : Ideal ℤ) [P.IsPrime] (hp : (2 : ℤ) ∈ P) :
    ¬ Hensel (Localization.AtPrime P) := by
  let S := Localization.AtPrime P
  have h₂ : (2 : S) ∈ maximalIdeal S := by
    simpa using (IsLocalization.AtPrime.to_map_mem_maximal_iff S P 2).mpr hp
  let F : Fin 1 → MvPolynomial (Fin 1) S := fun _ => X 0 * X 0 + X 0 + C 2
  have hroot (i : Fin 1) : value F 0 i ∈ maximalIdeal S := by
    simpa [value, F] using h₂
  have hu : IsUnit (jacobian F 0).det := by
    rw [Matrix.det_fin_one]
    simp [F, Derivation.leibniz]
  intro h
  obtain ⟨b, _, hb⟩ := (hensel_iff S).mp h 1 F 0 hroot hu
  have he : b 0 * b 0 + b 0 + 2 = 0 := by
    simpa [F, value] using congrFun hb 0
  let f : S →+* ℚ := IsLocalization.lift (M := P.primeCompl)
    (g := Int.castRingHom ℚ) (by
      intro x
      apply isUnit_iff_ne_zero.mpr
      have hx : (x : ℤ) ≠ 0 := fun e => x.property (e.symm ▸ P.zero_mem)
      exact Int.cast_ne_zero.mpr hx)
  have hr := congrArg f he
  simp only [map_add, map_mul, map_ofNat, map_zero] at hr
  nlinarith [sq_nonneg (2 * f (b 0) + 1)]

/-- The prime ideal (2) supplies an actual local ring for the negative test. -/
theorem exists_nonhensel : ∃ (P : Ideal ℤ) (_ : P.IsPrime), ¬Hensel (Localization.AtPrime P) := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hp : P.IsPrime := Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0) |>.mpr
    Int.prime_two
  exact ⟨P, hp, not_hensel_at_two P (Ideal.subset_span (Set.mem_singleton _))⟩

end SHIGURE.SimpleRoot
