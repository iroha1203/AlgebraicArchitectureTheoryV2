import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.SafetyIdeals
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Invariant quotients and test points

## Implementation notes

The coordinates in a quotient algebra give a universal test point. Testing there
recovers the ideal itself, including nilpotent information. This proves the converse
from stability on all test algebras to stability of the ideal. In the other direction
the induced algebra endomorphism gives a natural action on the represented points.
-/

namespace SHIGURE.PolynomialDynamics

open MvPolynomial

noncomputable section

/-- The ring map defining a scheme point lifts through a quotient exactly when
it annihilates the defining ideal. The lift is unique. -/
theorem quotient_factor_iff {A T : Type*} [CommRing A] [CommRing T]
    (I : Ideal A) (φ : A →+* T) :
    (∃! ψ : A ⧸ I →+* T, ψ.comp (Ideal.Quotient.mk I) = φ) ↔ I ≤ RingHom.ker φ := by
  constructor
  · rintro ⟨ψ, rfl, _⟩ p hp
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  · intro h
    have H : ∀ a ∈ I, φ a = 0 := fun _ ha => RingHom.mem_ker.mp (h ha)
    have e := Ideal.Quotient.lift_comp_mk I φ H
    exact ⟨_, e, fun _ he => Ideal.Quotient.ringHom_ext (he.trans e.symm)⟩

variable {m q : ℕ}

section Points

variable {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (op : Fin m → σ → MvPolynomial σ R) (ρ : Fin q → MvPolynomial σ R)

/-- Setting 24.1. The algebra maps out of the coordinate ring represent precisely
the points passing the bounded test, with the given coordinates. -/
theorem wordPoint_iff (L : ℕ) (x : σ → S) :
    (∃! ψ : MvPolynomial σ R ⧸ wordIdeal op ρ L →ₐ[R] S,
      ψ.comp (Ideal.Quotient.mkₐ R _) = aeval x) ↔
        ∀ i w, List.length w ≤ L → aeval (wordAction op w x) (ρ i) = 0 := by
  rw [← wordIdeal_le_eval_iff]
  constructor
  · rintro ⟨ψ, hψ, _⟩ p hp
    rw [RingHom.mem_ker, ← hψ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  · intro h
    have H : ∀ a ∈ wordIdeal op ρ L, aeval x a = 0 := fun _ ha => RingHom.mem_ker.mp (h ha)
    have e := Ideal.Quotient.liftₐ_comp (wordIdeal op ρ L)
      (aeval x : MvPolynomial σ R →ₐ[R] S) H
    exact ⟨_, e, fun _ he => Ideal.Quotient.algHom_ext R (he.trans e.symm)⟩

/-- The points of any invariant subset of the initial zero locus pass every word
test. No representability assumption on the subset is necessary. -/
theorem all_words_of_invariant (Z : Set (σ → S))
    (h₀ : ∀ x ∈ Z, ∀ i, aeval x (ρ i) = 0)
    (h : ∀ j, ∀ x ∈ Z, wordAction op [j] x ∈ Z) (x : σ → S) (hx : x ∈ Z) :
    ∀ i w, aeval (wordAction op w x) (ρ i) = 0 := by
  intro i w
  apply h₀
  induction w with
  | nil => exact hx
  | cons j w ih => exact h j _ ih

/-- Theorem 24.4(2). For an invariant ideal the pullback acts on the coordinate
ring as an algebra endomorphism over the original coefficient ring. -/
def quotientPull (I : Ideal (MvPolynomial σ R)) (j : Fin m)
    (h : Ideal.map (pull op j) I ≤ I) :
    MvPolynomial σ R ⧸ I →ₐ[R] MvPolynomial σ R ⧸ I :=
  Ideal.quotientMapₐ I (bind₁ (op j)) (Ideal.map_le_iff_le_comap.mp h)

/-- The quotient operation is induced by substitution before passing to the quotient. -/
theorem quotientPull_comp_mk (I : Ideal (MvPolynomial σ R)) (j : Fin m)
    (h : Ideal.map (pull op j) I ≤ I) :
    (quotientPull op I j h).toRingHom.comp (Ideal.Quotient.mk I) =
      (Ideal.Quotient.mk I).comp (pull op j) :=
  Ideal.quotientMap_comp_mk (Ideal.map_le_iff_le_comap.mp h)

/-- The induced operation on algebra points acts on the prescribed coordinates
by the original polynomial operation. -/
theorem quotientPull_point (I : Ideal (MvPolynomial σ R)) (j : Fin m)
    (h : Ideal.map (pull op j) I ≤ I) (ψ : MvPolynomial σ R ⧸ I →ₐ[R] S)
    (x : σ → S) (hx : ψ.comp (Ideal.Quotient.mkₐ R I) = aeval x) :
    (ψ.comp (quotientPull op I j h)).comp (Ideal.Quotient.mkₐ R I) =
      aeval (wordAction op [j] x) := by
  ext i
  rw [aeval_X, wordAction_cons, wordAction_nil]
  change ψ (Ideal.Quotient.mk I (pull op j (X i))) = _
  rw [pull_X]
  exact AlgHom.congr_fun hx _

/-- The universal point of a closed subscheme has exactly its defining equations. -/
theorem ker_quotient_point (I : Ideal (MvPolynomial σ R)) :
    RingHom.ker (aeval (fun i => Ideal.Quotient.mk I (X i)) :
      MvPolynomial σ R →ₐ[R] MvPolynomial σ R ⧸ I) = I := by
  have e := aeval_unique (Ideal.Quotient.mkₐ R I)
  change RingHom.ker (aeval (Ideal.Quotient.mkₐ R I ∘ X) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R ⧸ I) = I
  rw [← e]
  exact Ideal.mk_ker

end Points

universe u

variable {R : Type u} [CommRing R] {N d d₀ : ℕ}
  (op : Fin m → Fin N → MvPolynomial (Fin N) R)
  (ρ : Fin q → MvPolynomial (Fin N) R)

/-- Detection of closed subscheme containment by all test algebras. For the
converse it suffices to take the coordinates in the quotient by `J`. -/
theorem ideal_le_iff_points (I J : Ideal (MvPolynomial (Fin N) R)) :
    I ≤ J ↔ ∀ (S : Type u) [CommRing S] [Algebra R S] (x : Fin N → S),
      J ≤ RingHom.ker (aeval x : MvPolynomial (Fin N) R →ₐ[R] S) →
        I ≤ RingHom.ker (aeval x : MvPolynomial (Fin N) R →ₐ[R] S) := by
  refine ⟨fun h _ _ _ _ hx => h.trans hx, ?_⟩
  intro h
  have he := ker_quotient_point J
  exact (h _ (fun i => Ideal.Quotient.mk J (X i)) he.ge).trans he.le

/-- An operation preserves an ideal exactly when it preserves its zero locus
on every test algebra. -/
theorem stable_iff_points (I : Ideal (MvPolynomial (Fin N) R)) (j : Fin m) :
    Ideal.map (pull op j) I ≤ I ↔
      ∀ (S : Type u) [CommRing S] [Algebra R S] (x : Fin N → S),
        I ≤ RingHom.ker (aeval x : MvPolynomial (Fin N) R →ₐ[R] S) →
          I ≤ RingHom.ker (aeval (wordAction op [j] x) : MvPolynomial (Fin N) R →ₐ[R] S) := by
  rw [ideal_le_iff_points]
  refine forall_congr' fun S => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun x => forall_congr' fun _ => ?_
  rw [Ideal.map_le_iff_le_comap]
  have he : (RingHom.ker (aeval x : MvPolynomial (Fin N) R →ₐ[R] S)).comap (pull op j) =
      RingHom.ker (aeval (wordAction op [j] x) : MvPolynomial (Fin N) R →ₐ[R] S) := by
    ext p
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
    change aeval x (wordPull op [j] p) = 0 ↔ _
    rw [aeval_wordPull]
  rw [he]

/-- Theorem 24.4(1–2). Algebra points of the finite quotient are exactly the
safe points on every test algebra. -/
theorem safePoint_iff {S : Type*} [CommRing S] [Algebra R S]
    (hop : ∀ j r, (op j r).totalDegree ≤ d) (hρ : ∀ i, (ρ i).totalDegree ≤ d₀)
    (x : Fin N → S) :
    (∃! ψ : MvPolynomial (Fin N) R ⧸ wordIdeal op ρ (wordBound N m d d₀) →ₐ[R] S,
      ψ.comp (Ideal.Quotient.mkₐ R _) = aeval x) ↔
        ∀ i w, aeval (wordAction op w x) (ρ i) = 0 :=
  (wordPoint_iff op ρ _ x).trans (finite_test_iff op ρ hop hρ x)

end

end SHIGURE.PolynomialDynamics
