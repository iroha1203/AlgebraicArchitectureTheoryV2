import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.UniversalWordBound

/-! # Safety on all test algebras and the least invariant ideal

## Implementation notes

Evaluation on a test algebra is a homomorphism with a possibly nonradical kernel.
Both tests below use that kernel. The finite test is first stated for any stage
generating the whole ideal, so an explicit short identity can replace the general
search in Example 24.5. The least ideal supplies the equations for the largest
closed subscheme of Theorem 24.4.
-/

namespace SHIGURE.PolynomialDynamics

open MvPolynomial

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {m q : ℕ}

section TestAlgebras

variable {σ : Type*} [Algebra R S]
  (op : Fin m → σ → MvPolynomial σ R) (ρ : Fin q → MvPolynomial σ R)

/-- Setting 24.1. A point annihilates the defining ideal precisely when all the
bounded residuals vanish along its orbit. -/
theorem wordIdeal_le_eval_iff (L : ℕ) (x : σ → S) :
    wordIdeal op ρ L ≤ RingHom.ker (aeval x : MvPolynomial σ R →ₐ[R] S) ↔
      ∀ i w, List.length w ≤ L → aeval (wordAction op w x) (ρ i) = 0 := by
  rw [wordIdeal_le_iff]
  simp only [RingHom.mem_ker, aeval_wordPull]

/-- The integer point zero passes the empty-word test for translation but fails
at the next stage. -/
theorem translation_point :
    let f : Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℤ := fun _ r => X r + 1
    let g : Fin 1 → MvPolynomial (Fin 1) ℤ := fun _ => X 0
    let x : Fin 1 → ℤ := fun _ => 0
    (∀ i w, List.length w ≤ 0 → aeval (wordAction f w x) (g i) = 0) ∧
      aeval (wordAction f [0] x) (g 0) ≠ 0 := by
  intro f g x
  constructor
  · intro i w hw
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    exact aeval_X _ _
  · simp [g, wordAction_cons, f, x]

/-- Arbitrary finite words are tested against the unrestricted ideal. -/
theorem allIdeal_le_eval_iff (x : σ → S) :
    allIdeal op ρ ≤ RingHom.ker (aeval x : MvPolynomial σ R →ₐ[R] S) ↔
      ∀ i w, aeval (wordAction op w x) (ρ i) = 0 := by
  rw [allIdeal_le_iff]
  simp only [RingHom.mem_ker, aeval_wordPull]

/-- A finite stage generating the full ideal suffices on every test algebra. -/
theorem finite_test_iff_of_ideal_eq {L : ℕ} (h : allIdeal op ρ = wordIdeal op ρ L)
    (x : σ → S) :
    (∀ i w, List.length w ≤ L → aeval (wordAction op w x) (ρ i) = 0) ↔
      ∀ i w, aeval (wordAction op w x) (ρ i) = 0 := by
  rw [← wordIdeal_le_eval_iff, ← allIdeal_le_eval_iff, h]

/-- A finite test generating the full ideal ensures that after any word,
all residuals vanish for every subsequent word, with no length restriction. -/
theorem safe_after_word {L : ℕ} (h : allIdeal op ρ = wordIdeal op ρ L)
    (x : σ → S) (hx : ∀ i w, List.length w ≤ L → aeval (wordAction op w x) (ρ i) = 0)
    (v : List (Fin m)) :
    ∀ i w, aeval (wordAction op w (wordAction op v x)) (ρ i) = 0 := by
  intro i w
  rw [← wordAction_append]
  exact (finite_test_iff_of_ideal_eq op ρ h x).mp hx i _

end TestAlgebras

variable {N d d₀ : ℕ} (op : Fin m → Fin N → MvPolynomial (Fin N) R)
  (ρ : Fin q → MvPolynomial (Fin N) R)
  (hop : ∀ j r, (op j r).totalDegree ≤ d) (hρ : ∀ i, (ρ i).totalDegree ≤ d₀)

include hop hρ

/-- Theorem 24.4(1). The computed bound suffices, uniformly in the test algebra,
the point and the number of residuals. -/
theorem finite_test_iff [Algebra R S] (x : Fin N → S) :
    (∀ i w, List.length w ≤ wordBound N m d d₀ → aeval (wordAction op w x) (ρ i) = 0) ↔
      ∀ i w, aeval (wordAction op w x) (ρ i) = 0 :=
  finite_test_iff_of_ideal_eq op ρ (allIdeal_eq_wordIdeal op ρ hop hρ) x

/-- Theorem 24.4(2). In the order on ideals the maximality statement is a least
element property. It includes containment of the original residuals and stability. -/
theorem wordIdeal_isLeast :
    IsLeast {K | wordIdeal op ρ 0 ≤ K ∧ ∀ j, Ideal.map (pull op j) K ≤ K}
      (wordIdeal op ρ (wordBound N m d d₀)) := by
  rw [← allIdeal_eq_wordIdeal op ρ hop hρ]
  exact ⟨⟨wordIdeal_le_allIdeal op ρ 0, map_allIdeal_le op ρ⟩,
    fun _ h => allIdeal_le_of_stable op ρ h.1 h.2⟩

/-- Theorem 24.4(3). After any change of coefficients the extension of the
computed ideal still generates all words, even if some degrees drop. -/
theorem wordIdeal_map_eq_allIdeal (φ : R →+* S) :
    Ideal.map (MvPolynomial.map φ) (wordIdeal op ρ (wordBound N m d d₀)) =
      allIdeal (fun j r => MvPolynomial.map φ (op j r)) (fun i => MvPolynomial.map φ (ρ i)) := by
  rw [map_wordIdeal]
  exact (allIdeal_eq_wordIdeal _ _
    (fun j r => (totalDegree_map_le φ (op j r)).trans (hop j r))
    (fun i => (totalDegree_map_le φ (ρ i)).trans (hρ i))).symm

/-- Theorem 24.4(4). The ideal iteration has stopped by the computed stage. -/
theorem wordIdeal_stabilizes {L : ℕ} (hL : wordBound N m d d₀ ≤ L) :
    wordIdeal op ρ (wordBound N m d d₀) = wordIdeal op ρ L :=
  wordIdeal_eq_of_allIdeal_eq _ _ (allIdeal_eq_wordIdeal op ρ hop hρ) hL

end

end SHIGURE.PolynomialDynamics
