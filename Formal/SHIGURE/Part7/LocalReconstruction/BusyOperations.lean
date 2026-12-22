import Formal.SHIGURE.Part7.LocalReconstruction.BusyReconstruction

/-! # The retained ambient operations of the phase ledger

## Implementation notes

For the Busy record in Theorem 22.2a(3) each ambient graph is retained on
all tuples. Its parameter formula is checked against the original operation
of Example 8.15. Passing to solutions is a separate condition. We exhibit
the automatic factorizations here and isolate the only conditional one,
the Busy update, in the universal application calculation.
-/

universe u

namespace SHIGURE.Reconstruction.Phase

open ConstrainedChanges.PhaseLedger MvPolynomial

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Ordered pair of balances. -/
def vec2 {A : Type u} (a b : A) : Fin 2 → A := Fin.cases a (fun _ => b)

/-- Simp projects index zero of a pair to its first balance. -/
@[simp] theorem vec2_zero {A : Type u} (a b : A) : vec2 a b 0 = a := rfl

/-- Simp projects index one of a pair to its second balance. -/
@[simp] theorem vec2_one {A : Type u} (a b : A) : vec2 a b 1 = b := rfl

/-- Interpret a pair in the original ledger carrier. -/
def pair (x : Fin 2 → S) : Idle S := (x 0, x 1)

/-- The ambient initialization graph, retaining the snapshot acquisition. -/
def acquire (R : Type u) [CommRing R] : Polynomial.Graph R (Fin 2) (Fin 3) :=
  Polynomial.Graph.readPolynomial (vec3 (X 0) (X 1) (X 1))

/-- The update on idle states with its external input in the last slot. -/
def idleUpdate (p : Parameters R) : Polynomial.Graph R (Fin 3) (Fin 2) :=
  Polynomial.Graph.readPolynomial
    (vec2 (X 0 + (1 - C p.delta) * X 2) (X 1 + C p.delta * X 2))

/-- The ambient finish graph, retaining the named interpolation coefficient. -/
def release (p : Parameters R) : Polynomial.Graph R (Fin 3) (Fin 2) :=
  Polynomial.Graph.readPolynomial (vec2 (X 0 + C p.mu * X 2)
    (X 1 - C p.mu * ((1 - C p.rho) * X 1 + C p.rho * X 2)))

/-- The idle observation on all states. -/
def observeIdle (R : Type u) [CommRing R] : Polynomial.Graph R (Fin 2) (Fin 1) :=
  Polynomial.Graph.readPolynomial (fun _ => X 0 + X 1)

/-- The busy observation returns the sum of the balances on every ambient state. -/
def observeBusy (R : Type u) [CommRing R] : Polynomial.Graph R (Fin 3) (Fin 1) :=
  Polynomial.Graph.readPolynomial (fun _ => X 0 + X 1)

section Evaluation

variable (p : Parameters R) [Algebra R S]

/-- Acquisition reads the original initialization operation on all input pairs. -/
theorem acquire_apply (R : Type u) [CommRing R] [Algebra R S] (x : Fin 2 → S) :
    triple ((acquire R).app S x) = begin S (pair x) := by
  change (((acquire R).app S x) 0, ((acquire R).app S x) 1, ((acquire R).app S x) 2) =
    (x 0, x 1, x 1)
  simp only [acquire, Polynomial.Graph.app_readPolynomial, vec3_zero, vec3_one,
    vec3_two, aeval_X]

/-- The idle application graph reads the original Part 3 operation. -/
theorem idleUpdate_apply (x : Fin 3 → S) :
    pair ((idleUpdate p).app S x) =
      applyIdle S (Parameters.map R (algebraMap R S) p) (x 2) (x 0, x 1) := by
  simp only [pair, idleUpdate, Polynomial.Graph.app_readPolynomial, vec2_zero, vec2_one,
    map_add, map_mul, map_sub, map_one, aeval_C, aeval_X]
  rfl

/-- The ambient finish table computes the given Part 3 finish on every triple. -/
theorem release_apply (x : Fin 3 → S) :
    pair ((release p).app S x) = finish S (Parameters.map R (algebraMap R S) p) (triple x) := by
  simp only [pair, release, Polynomial.Graph.app_readPolynomial, vec2_zero, vec2_one,
    map_add, map_mul, map_sub, map_one, aeval_C, aeval_X]
  rfl

/-- The idle observation is the sum of the balances. -/
theorem observeIdle_apply (R : Type u) [CommRing R] [Algebra R S] (x : Fin 2 → S) :
    (observeIdle R).app S x 0 = readIdle S (pair x) := by
  rw [observeIdle, Polynomial.Graph.app_readPolynomial, map_add, aeval_X, aeval_X]
  rfl

/-- The sum of the two balances is the busy observation, independent of the snapshot. -/
theorem observeBusy_apply (R : Type u) [CommRing R] [Algebra R S] (x : Fin 3 → S) :
    (observeBusy R).app S x 0 = readBusy S (triple x) := by
  rw [observeBusy, Polynomial.Graph.app_readPolynomial, map_add, aeval_X, aeval_X]
  rfl

/-- A successful finish preserves the observed sum on precisely the Busy states. -/
theorem release_observation_iff (x : Fin 3 → S) :
    (observeIdle R).app S ((release p).app S x) 0 = (observeBusy R).app S x 0 ↔
      (state p).Holds x := by
  rw [observeIdle_apply, observeBusy_apply, release_apply, ← sub_eq_zero,
    read_finish, holds_state_iff]

end Evaluation

/-- A free ambient sort is the presentation with no equations. -/
def free (R : Type u) [CommRing R] (n : ℕ) : Equation.Presentation R := ⟨n, ⊥⟩

/-- Acquisition automatically factors through the Busy state law. -/
theorem acquire_factors (p : Parameters R) :
    ∃ G : Equation.Graph (free R 2) (state p), G.Factors (acquire R) := by
  rw [Equation.Graph.exists_factors_iff, holds_state_iff, acquire_apply]
  exact law_begin _ _ _

/-- Finish and observation, whose targets are free, automatically have restricted graphs. -/
theorem free_factors (P : Equation.Presentation R) {n : ℕ}
    (F : Polynomial.Graph R (Fin P.rank) (Fin n)) :
    ∃ G : Equation.Graph P (free R n), G.Factors F := by
  rw [Equation.Graph.exists_factors_iff, Equation.Presentation.holds_iff]
  exact bot_le

/-- Two ambient finish formulas agree on every old Busy test, even over rings
with zero divisors. This uses the Part 3 comparison with the repaired formula. -/
theorem release_on_old (δ μ : R) (A : CommAlgCat.{u} R)
    (x : (state (oldParameters R δ μ)).Point A) :
    (release (oldParameters R δ μ)).app A x.val =
      (release ⟨δ, μ, 1⟩).app A x.val := by
  have h := (holds_state_iff (oldParameters R δ μ) x.val).mp x.property
  have old : Parameters.map R (algebraMap R A) (oldParameters R δ μ) =
      oldParameters A (algebraMap R A δ) (algebraMap R A μ) :=
    Parameters.ext rfl rfl (map_zero (algebraMap R A))
  have repaired : Parameters.map R (algebraMap R A) ⟨δ, μ, 1⟩ =
      ⟨algebraMap R A δ, algebraMap R A μ, 1⟩ :=
    Parameters.ext rfl rfl (map_one (algebraMap R A))
  rw [old] at h
  have e : pair ((release (oldParameters R δ μ)).app A x.val) =
      pair ((release ⟨δ, μ, 1⟩).app A x.val) := by
    rw [release_apply, release_apply, old, repaired]
    exact old_finish_eq_repaired A (algebraMap R A δ) (algebraMap R A μ) ⟨_, h⟩
  funext j
  fin_cases j
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

/-- With the original domain fixed, even the complete solution graph can
forget distinct ambient coefficients. The two graphs differ at `(0, 0, 1)`. -/
theorem forgotten_finish :
    (∃ G : Equation.Graph (state (oldParameters ℤ 0 1)) (free ℤ 2),
      G.Factors (release (oldParameters ℤ 0 1)) ∧ G.Factors (release ⟨0, 1, 1⟩)) ∧
    release (oldParameters ℤ 0 1) ≠ release ⟨0, 1, 1⟩ := by
  obtain ⟨G, h⟩ := free_factors (state (oldParameters ℤ 0 1)) (release (oldParameters ℤ 0 1))
  refine ⟨⟨G, h, fun A x => (release_on_old 0 1 A x).symm.trans (h A x)⟩, ?_⟩
  intro e
  have h' := congrArg (fun F : Polynomial.Graph ℤ (Fin 3) (Fin 2) =>
    (pair (F.app ℤ (vec3 0 0 1))).2) e
  simp only [release_apply] at h'
  exact (by decide : ¬(0 - 1 * ((1 - 0) * 0 + 0 * 1) : ℤ) =
    0 - 1 * ((1 - 1) * 0 + 1 * 1)) h'

end

end SHIGURE.Reconstruction.Phase
