import Formal.SHIGURE.Part7.LocalReconstruction.QuotientMaps
import Formal.SHIGURE.Part3.ConstrainedChanges.PathExamples

/-! # The Busy quotient and its universal application equation

## Implementation notes

Theorem 22.2a(3) uses the actual state law and operations of Example 8.15.
The input for application is the Busy equation with a fourth free variable.
We first substitute the ambient update at the universal input in this
quotient. Evaluating the resulting class at the zero balances, zero snapshot
and unit input recovers the coefficient condition. The converse kills the
whole universal class and therefore gives a graph on every test algebra.
This argument also applies to rings with zero divisors.
-/

universe u

namespace SHIGURE.Reconstruction.Phase

open ConstrainedChanges.PhaseLedger MvPolynomial

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The ordered triple of coordinates for a busy state or a parameter record. -/
def vec3 {A : Type u} (a b c : A) : Fin 3 → A := Fin.cases a (Fin.cases b (fun _ => c))

/-- Simp projects index zero of a triple to its first coordinate. -/
@[simp] theorem vec3_zero {A : Type u} (a b c : A) : vec3 a b c 0 = a := rfl

/-- Simp projects index one of a triple to its second coordinate. -/
@[simp] theorem vec3_one {A : Type u} (a b c : A) : vec3 a b c 1 = b := rfl

/-- Simp projects index two of a triple to its third coordinate. -/
@[simp] theorem vec3_two {A : Type u} (a b c : A) : vec3 a b c 2 = c := rfl

/-- Interpret an ordered coordinate tuple as the original Part 3 ambient state. -/
def triple (x : Fin 3 → S) : AmbientBusy S := (x 0, x 1, x 2)

/-- The first slot of the transported record is the image of the split coefficient. -/
theorem map_delta (φ : R →+* S) (p : Parameters R) :
    (Parameters.map R φ p).delta = φ p.delta := rfl

/-- The second slot is the image of the original compaction coefficient. -/
theorem map_mu (φ : R →+* S) (p : Parameters R) :
    (Parameters.map R φ p).mu = φ p.mu := rfl

/-- The third slot retains the image of the interpolation coefficient. -/
theorem map_rho (φ : R →+* S) (p : Parameters R) :
    (Parameters.map R φ p).rho = φ p.rho := rfl

/-- The Busy equation in the coordinates `B, C, z` of Example 8.15. -/
def lawPolynomial (p : Parameters R) : MvPolynomial (Fin 3) R :=
  C p.mu * (1 - C p.rho) * (X 2 - X 1)

/-- The primitive ideal of the Busy carrier. -/
def state (p : Parameters R) : Equation.Presentation R :=
  ⟨3, Ideal.span {lawPolynomial p}⟩

/-- Domain of the update, in the coordinates `B, C, z, u` with free input `u`. -/
def withInput (p : Parameters R) : Equation.Presentation R :=
  ⟨4, Ideal.span {C p.mu * (1 - C p.rho) * (X 2 - X 1)}⟩

/-- The original Busy update retained on the entire ambient four-space. -/
def update (p : Parameters R) : Polynomial.Graph R (Fin 4) (Fin 3) :=
  Polynomial.Graph.readPolynomial
    (vec3 (X 0 + (1 - C p.delta) * X 3) (X 1 + C p.delta * X 3) (X 2))

variable (p : Parameters R) [Algebra R S]

/-- Evaluation of the primitive equation is the original Part 3 law at the
transported parameters. -/
theorem lawPolynomial_eval (x : Fin 3 → S) :
    aeval x (lawPolynomial p) =
      law S (Parameters.map R (algebraMap R S) p) (triple x) := by
  simp only [lawPolynomial, map_mul, map_sub, map_one, aeval_C, aeval_X]
  rfl

/-- The quotient presentation represents precisely the actual Busy carrier. -/
theorem holds_state_iff (x : Fin 3 → S) :
    (state p).Holds x ↔ law S (Parameters.map R (algebraMap R S) p) (triple x) = 0 := by
  rw [Equation.Presentation.holds_singleton _ (lawPolynomial p) rfl]
  change aeval x (lawPolynomial p) = 0 ↔ _
  rw [lawPolynomial_eval]

/-- Exact equivalence with the original Part 3 Busy state type over every test. -/
def busyEquiv (S : Type u) [CommRing S] [Algebra R S] :
    (state p).Point S ≃ Busy S (Parameters.map R (algebraMap R S) p) where
  toFun x := ⟨triple x.val, (holds_state_iff p _).mp x.property⟩
  invFun x := ⟨vec3 x.val.1 x.val.2.1 x.val.2.2, (holds_state_iff p _).mpr x.property⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    change Fin 3 at j
    fin_cases j <;> rfl
  right_inv _ := rfl

/-- A free input can be paired with exactly the original Busy solutions. -/
theorem holds_input_iff (x : Fin 4 → S) :
    (withInput p).Holds x ↔
      law S (Parameters.map R (algebraMap R S) p) (x 0, x 1, x 2) = 0 := by
  rw [Equation.Presentation.holds_singleton _
    (C p.mu * (1 - C p.rho) * (X 2 - X 1)) rfl]
  change aeval x (C p.mu * (1 - C p.rho) * (X 2 - X 1)) = 0 ↔ _
  simp only [map_mul, map_sub, map_one, aeval_C, aeval_X]
  rfl

/-- The ambient update graph at any test algebra is the given Example 8.15 formula. -/
theorem update_apply (x : Fin 4 → S) :
    triple ((update p).app S x) =
      applyBusy S (Parameters.map R (algebraMap R S) p) (x 3) (x 0, x 1, x 2) := by
  simp only [triple, update, Polynomial.Graph.app_readPolynomial, vec3_zero, vec3_one,
    vec3_two, map_add, map_mul, map_sub, map_one, aeval_C, aeval_X]
  rfl

/-- The quotient class tested by the primitive application preservation condition. -/
def residual : (withInput p).Coord :=
  aeval ((update p).app (withInput p).Coord (withInput p).universal.val) (lawPolynomial p)

/-- Theorem 22.2a(3). The universal application differs from the source law by
the displayed coefficient times the generic external input. -/
theorem residual_eq :
    residual p = -(algebraMap R (withInput p).Coord (p.mu * p.delta * (1 - p.rho)) *
      (withInput p).universal.val (3 : Fin 4)) := by
  have h := (holds_input_iff p _).mp (withInput p).universal.property
  rw [residual, lawPolynomial_eval, update_apply, law_apply, h, zero_sub]
  simp only [map_mu, map_delta, map_rho, map_mul, map_sub, map_one]

/-- The specific input `(0, 0, 0, 1)` is a solution independently of the parameters. -/
def unitTest : (withInput p).Point R :=
  ⟨Fin.cases 0 (vec3 0 0 1), (holds_input_iff p _).mpr (by
    change law R _ (0, 0, 0) = 0
    exact law_begin R _ (0, 0))⟩

/-- Evaluating the class at `(0, 0, 0, 1)` recovers the negative coefficient residual. -/
theorem residual_unitTest :
    (withInput p).ev (unitTest p) (residual p) = -(p.mu * p.delta * (1 - p.rho)) := by
  rw [residual_eq, map_neg, map_mul, AlgHom.commutes, Equation.Presentation.universal_val,
    Equation.Presentation.ev_X]
  change -(p.mu * p.delta * (1 - p.rho) * 1) = _
  rw [mul_one]

/-- Theorem 22.2a(3). The specified ambient update factors on all algebras
exactly when the named parameters satisfy the recovered polynomial equation. -/
theorem factors_iff :
    (∃ G : Equation.Graph (withInput p) (state p), G.Factors (update p)) ↔
      p.mu * p.delta * (1 - p.rho) = 0 := by
  rw [Equation.Graph.exists_factors_iff, Equation.Presentation.holds_singleton _
    (lawPolynomial p) rfl]
  change residual p = 0 ↔ _
  constructor
  · intro h
    have e := residual_unitTest p
    rw [h, map_zero, eq_comm, neg_eq_zero] at e
    exact e
  · intro h
    rw [residual_eq, h, map_zero, zero_mul, neg_zero]

/-- The all-algebra factorization test recovers the actual semantic candidate
condition, including every permitted word of the phase ledger. -/
theorem factors_iff_words :
    (∃ G : Equation.Graph (withInput p) (state p), G.Factors (update p)) ↔
      Closed R p ∧ AllWordsPreserved R p :=
  (factors_iff p).trans (closed_all_words_iff R p).symm

/-- Over the integers with δ = μ = 1 and ρ = 0, the Busy update `apply`
does not factor through the Busy state. -/
theorem old_rejected :
    ¬ ∃ G : Equation.Graph (withInput (oldParameters ℤ 1 1)) (state (oldParameters ℤ 1 1)),
      G.Factors (update (oldParameters ℤ 1 1)) := by
  rw [factors_iff]
  exact (by decide : ¬(1 : ℤ) * 1 * (1 - 0) = 0)

/-- The repaired coefficient works for all parameters in every commutative ring. -/
theorem repaired_accepted (δ μ : R) :
    let q : Parameters R := ⟨δ, μ, 1⟩
    ∃ G : Equation.Graph (withInput q) (state q), G.Factors (update q) := by
  intro q
  rw [factors_iff]
  simp [q]

/-- Unit parameters force the retained interpolation coefficient to equal one. -/
theorem rho_eq_one (hδ : IsUnit p.delta) (hμ : IsUnit p.mu)
    {G : Equation.Graph (withInput p) (state p)} (hG : G.Factors (update p)) :
    p.rho = 1 :=
  coefficient_eq_one R p hδ hμ ((factors_iff_words p).mp ⟨G, hG⟩).1

/-- The recovered carrier is the full ambient triple space on every test algebra. -/
theorem full_carrier (hδ : IsUnit p.delta) (hμ : IsUnit p.mu)
    {G : Equation.Graph (withInput p) (state p)} (hG : G.Factors (update p)) (x : Fin 3 → S) :
    (state p).Holds x := by
  have h : Parameters.map R (algebraMap R S) p =
      ⟨algebraMap R S p.delta, algebraMap R S p.mu, 1⟩ := by
    apply Parameters.ext (map_delta _ p) (map_mu _ p)
    rw [map_rho, rho_eq_one p hδ hμ hG, map_one]
  rw [holds_state_iff, h]
  exact repaired_law S _ _ _

end

end SHIGURE.Reconstruction.Phase
