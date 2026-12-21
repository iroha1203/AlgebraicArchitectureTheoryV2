import Formal.SHIGURE.Part7.FiniteDetermination.ArtinDetermination

/-!
# Repeated squaring and first failure, Example 23.4

## Implementation notes

Every stage appends one multiplication in the original context. At
stage zero the latest name is the observation `t`. At each positive
stage the latest name is the newly added auxiliary variable. This
convention includes the initial step `y₁ = t²` and lets the construction
use an ordinary recursion without supplying an eliminated polynomial.

The same syntactic system supplies the degree, the polynomial, and
the pointed tests. We use Chapter 12's truncated polynomial ring
directly for the negative test.

Taking the single power as the input Law would erase the intermediate
names and bypass the degree calculation through the original context.
-/

namespace SHIGURE.FiniteArtin

open MvPolynomial IsLocalRing Jet

universe u v
variable {k : Type u} {R : Type v}

/-- The latest name at stage `h`, starting from the observed variable. -/
def latest : (h : ℕ) → Names 1 h
  | 0 => .inl 0
  | _ + 1 => .inr 0

/-- The actual declarations `y₁ = t²`, `yᵢ₊₁ = yᵢ²` of Example 23.4. -/
def squarings (k : Type u) : (h : ℕ) → Context k 1 h
  | 0 => .empty
  | h + 1 => .snoc (squarings k h) (.mul (.var (latest h)) (.var (latest h)))

/-- The additional Law is the vanishing of the last auxiliary variable. -/
def squareChain (k : Type u) (h : ℕ) : System k 1 h 1 where
  ctx := squarings k h
  law _ := .var (latest h)

/-- Four declarations compute degree sixteen directly from the source syntax. -/
theorem squareChain_four (k : Type u) : (squareChain k 4).bound = 16 := rfl

/-- The computed weight of the latest name doubles at every stage. -/
theorem squarings_last_degree (k : Type u) (h : ℕ) :
    Sum.elim (fun _ => 1) (squarings k h).degrees (latest h) = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [latest]
    simp only [Sum.elim_inr, squarings, Context.degrees, Fin.cons_zero, Expr.degree]
    rw [ih, pow_succ, Nat.mul_two]

/-- At every height the executable bound of Proposition 23.3 is exact. -/
theorem squareChain_bound (k : Type u) (h : ℕ) : (squareChain k h).bound = 2 ^ h := by
  simp only [System.bound, System.maximum, squareChain, Expr.degree, Nat.max_zero]
  exact squarings_last_degree k h

/-- Successive substitution gives the indicated power in every target ring. -/
theorem squarings_last_value [CommSemiring R] (c : k → R) (z : Fin 1 → R) (h : ℕ) :
    Sum.elim z ((squarings k h).solve c z) (latest h) = z 0 ^ (2 ^ h) := by
  induction h with
  | zero => rw [latest, Sum.elim_inl, pow_zero, pow_one]
  | succ h ih =>
    rw [latest]
    simp only [Sum.elim_inr, squarings, Context.solve, Fin.cons_zero, Expr.value]
    rw [ih, pow_succ (2 : ℕ), pow_mul, sq]

/-- Example 23.4. Elimination of the triangular chain gives the formal
residual `t^(2^h)`, including in positive characteristic. -/
theorem squareChain_residual (k : Type u) [CommSemiring k] (h : ℕ) (j : Fin 1) :
    (squareChain k h).residual j = X 0 ^ (2 ^ h) :=
  squarings_last_value C X h

variable (k : Type u) [Field k] (h : ℕ)

/-- The computed bound is attained by the actual residual of Example 23.4. -/
theorem squareChain_degree_eq_bound (j : Fin 1) :
    ((squareChain k h).residual j).totalDegree = (squareChain k h).bound := by
  rw [squareChain_residual, totalDegree_X_pow, squareChain_bound]

/-- The base model above the origin, with every auxiliary value computed
by the original recurrence. -/
def chainOrigin : (squareChain k h).Model k :=
  ⟨(0, (squarings k h).solve (algebraMap k k) 0), by
    apply ((squareChain k h).isExtension_iff _ _).mpr
    refine ⟨rfl, fun j => ?_⟩
    rw [squareChain_residual, map_pow, aeval_X]
    exact zero_pow (Nat.pow_pos (by decide : 0 < 2)).ne'⟩

/-- Example 23.4. Every pointed lift of order smaller than `2^h` extends
uniquely on every test algebra in Proposition 23.3. -/
theorem squareChain_passes {r : ℕ} (hr : r < 2 ^ h) :
    (squareChain k h).Passes (chainOrigin k h) r := by
  intro T _ _ _ _ ρ hρ z hz
  rw [(squareChain k h).pointed_extension_iff _ _ _ hz]
  intro j
  rw [squareChain_residual, map_pow, aeval_X]
  exact pow_zero_of_reduction hr ρ hρ (hz 0)

/-- Example 23.4. The explicit observation `t ↦ ε` in
`k[ε]/(ε^(2^h+1))` fails to extend even before imposing reduction on
the prospective auxiliary values. -/
theorem squareChain_eps_fails :
    ¬ ∃ y, (squareChain k h).IsExtension (fun _ => eps k (2 ^ h + 1)) y := by
  rintro ⟨y, hy⟩
  have he := (((squareChain k h).isExtension_iff _ _).mp hy).2 0
  rw [squareChain_residual, map_pow, aeval_X] at he
  exact jet_top_ne k _ he

/-- Example 23.4. The preceding lift refutes the actual universal predicate
at the computed degree. -/
theorem squareChain_fails : ¬ (squareChain k h).Passes (chainOrigin k h) (2 ^ h) :=
  System.not_passes_of_eps _ _ rfl _ (squareChain_eps_fails k h)

/-- The two test results give precisely the two ideal premises for the
general specified residual at the end of Example 23.4. -/
theorem squareChain_order :
    (squareChain k h).residualIdeal 0 ≤ maximalIdeal (Stalk (0 : Fin 1 → k)) ^ (2 ^ h) ∧
    ¬ (squareChain k h).residualIdeal 0 ≤ maximalIdeal (Stalk (0 : Fin 1 → k)) ^ (2 ^ h + 1) := by
  have hp : 0 < 2 ^ h := Nat.pow_pos (by decide)
  have hlo := ((squareChain k h).passes_iff (chainOrigin k h) (2 ^ h - 1)).mp
    (squareChain_passes k h (Nat.sub_lt hp Nat.zero_lt_one))
  rw [Nat.sub_add_cancel hp] at hlo
  exact ⟨hlo, fun hJ => squareChain_fails k h
    (((squareChain k h).passes_iff (chainOrigin k h) (2 ^ h)).mpr hJ)⟩

/-- A positive check of the global conclusion using the same old relation
as the supplemental example. The new Law repeats `y = x^N` as a residual,
so cancellations after elimination are essential. -/
def repeatedLaw (k : Type u) [One k] [Neg k] (N : ℕ) : System k 1 1 1 where
  ctx := (hiddenPower k N).ctx
  law _ := .add (.var (.inr 0)) (.mul (.const (-1)) (.power (.var (.inl 0)) N))

/-- The syntactic bound still reads the power even when its terms cancel. -/
theorem repeatedLaw_bound (N : ℕ) : (repeatedLaw k N).bound = N := by
  simp only [System.bound, System.maximum, repeatedLaw, hiddenPower, Expr.degree,
    Expr.degree_power, Sum.elim_inr, Sum.elim_inl, Context.degrees, Fin.cons_zero,
    Nat.mul_one, Nat.zero_add, max_self, Nat.max_zero]

/-- Formal cancellation after reading the old relation. -/
theorem repeatedLaw_zero (N : ℕ) (j : Fin 1) : (repeatedLaw k N).residual j = 0 := by
  simp only [System.residual, repeatedLaw, hiddenPower, Expr.value, Sum.elim_inr,
    Context.solve, Fin.cons_zero, Expr.value_power _ (map_one _), Sum.elim_inl,
    map_neg, map_one, neg_one_mul, add_neg_cancel]

/-- The same origin is a model when the additional Law repeats the old one. -/
def repeatedOrigin (N : ℕ) (hN : 0 < N) : (repeatedLaw k N).Model k :=
  ⟨(0, 0), ((repeatedLaw k N).isExtension_iff _ _).mpr
    ⟨(((hiddenPower k N).isExtension_iff _ _).mp (hiddenPower_origin k N hN)).1,
      fun j => by rw [repeatedLaw_zero, map_zero]⟩⟩

/-- The repeated Law passes at the actual computed bound on every local
Artin algebra for the same original relation as in the counterexample. -/
theorem repeatedLaw_passes (N : ℕ) (hN : 0 < N) :
    (repeatedLaw k N).Passes (repeatedOrigin k N hN) (repeatedLaw k N).bound :=
  ((repeatedLaw k N).passes_bound_iff _).mpr (repeatedLaw_zero k N)

/-- The global comparison of Proposition 23.3 recovers the full power
assignment on every coefficient algebra, including nonreduced ones. -/
theorem repeatedLaw_recovery (N : ℕ) (hN : 0 < N) [CommRing R] [Algebra k R]
    (z : Fin 1 → R) : ∃! p : (repeatedLaw k N).Model R,
      p.val.1 = z ∧ p.val.2 0 = z 0 ^ N := by
  obtain ⟨_, ⟨e, he, hi⟩, _⟩ := (repeatedLaw k N).recovery _ (repeatedLaw_passes k N hN) R
  refine ⟨e.symm z, ⟨(he _).symm.trans (e.apply_symm_apply z), ?_⟩, ?_⟩
  · rw [hi]
    simp only [repeatedLaw, hiddenPower, Context.solve, Fin.cons_zero,
      Expr.value_power _ (map_one _), Expr.value, Sum.elim_inl]
  · intro p hp
    exact e.injective ((he p).trans (hp.1.trans (e.apply_symm_apply z).symm))

end SHIGURE.FiniteArtin
