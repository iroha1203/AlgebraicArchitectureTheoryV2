import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Primitive formulas and triangular elimination in Proposition 23.3

## Implementation notes

The degree calculation reads syntax. Passing a normalized polynomial would lose
cancellations in the input and would require computations with the field. The
constructors for addition and multiplication account for every polynomial,
including negative coefficients. An expression with `n` auxiliary names has
indices in `Fin d ⊕ Fin n`. Each declaration adds its name at index zero and
shifts older names by one, so a forward reference has no constructor.

The vector `rhs` evaluates the original equations on *given* values. The vector
`solve` computes the values by substitution. Keeping them separate lets us
check existence and uniqueness against the original equations.
-/

namespace SHIGURE.FiniteArtin

universe u v w

variable {k : Type u} {σ : Type v} {d n m : ℕ}

/-- Primitive polynomial syntax of Proposition 23.3, before simplification. -/
inductive Expr (k : Type u) (σ : Type v) where
  /-- A coefficient in the fixed field. -/
  | const (c : k)
  /-- A variable in the current context. -/
  | var (i : σ)
  /-- Primitive sum. -/
  | add (p q : Expr k σ)
  /-- Primitive product. -/
  | mul (p q : Expr k σ)

namespace Expr

variable {R : Type w} [CommSemiring R]

/-- Evaluate a primitive formula in the target ring with the given coefficients. -/
def value (c : k → R) (x : σ → R) : Expr k σ → R
  | .const a => c a
  | .var i => x i
  | .add p q => value c x p + value c x q
  | .mul p q => value c x p * value c x q

/-- Syntactic degree after assigning a bound to each input variable. -/
def degree (b : σ → ℕ) : Expr k σ → ℕ
  | .const _ => 0
  | .var i => b i
  | .add p q => max (degree b p) (degree b q)
  | .mul p q => degree b p + degree b q

/-- Repeated multiplication in the source syntax of the examples after (23.2). -/
def power [One k] (p : Expr k σ) : ℕ → Expr k σ
  | 0 => .const 1
  | n + 1 => .mul (power p n) p

/-- Powers in primitive formulas evaluate to the ordinary ring powers. -/
theorem value_power [One k] (c : k → R) (hc : c 1 = 1) (x : σ → R)
    (p : Expr k σ) (N : ℕ) : value c x (power p N) = value c x p ^ N := by
  induction N with
  | zero => exact hc.trans (pow_zero _).symm
  | succ n ih => rw [power, value, ih, pow_succ]

end Expr

/-- The variable names in scope at step `n` of Proposition 23.3. -/
abbrev Names (d n : ℕ) := Fin d ⊕ Fin n

/-- A sequence of triangular auxiliary definitions, including the existing relations. -/
inductive Context (k : Type u) (d : ℕ) : ℕ → Type u where
  /-- Initially only observations are available. -/
  | empty : Context k d 0
  /-- The right hand side can only mention earlier variables. -/
  | snoc {n : ℕ} (prev : Context k d n) (expr : Expr k (Names d n)) : Context k d (n + 1)

namespace Context

variable {R : Type w} [CommSemiring R]

/-- Right hand sides of all original equations at a proposed assignment. -/
def rhs (c : k → R) (z : Fin d → R) :
    {n : ℕ} → Context k d n → (Fin n → R) → Fin n → R
  | _, .empty, _ => Fin.elim0
  | _, .snoc prev e, y =>
    Fin.cons (e.value c (Sum.elim z (Fin.tail y))) (rhs c z prev (Fin.tail y))

/-- Triangular substitution in the target ring, also used symbolically in `k[z]`. -/
def solve (c : k → R) (z : Fin d → R) : {n : ℕ} → Context k d n → Fin n → R
  | _, .empty => Fin.elim0
  | _, .snoc prev e =>
    let y := solve c z prev
    Fin.cons (e.value c (Sum.elim z y)) y

/-- Degree bounds computed successively from the preceding declarations. -/
def degrees : {n : ℕ} → Context k d n → Fin n → ℕ
  | _, .empty => Fin.elim0
  | _, .snoc prev e =>
    let b := degrees prev
    Fin.cons (e.degree (Sum.elim (fun _ => 1) b)) b

end Context

/-- The triangular definitions and the finite additional Laws of Proposition 23.3.
Each Law is a polynomial expression required to vanish. -/
@[ext] structure System (k : Type u) (d n m : ℕ) where
  /-- The old equations, before adding the new Laws. -/
  ctx : Context k d n
  /-- Additional primitive expressions in all the variables. -/
  law : Fin m → Expr k (Names d n)

namespace System

/-- Maximum of a finite list of syntactic bounds, with empty maximum zero. -/
def maximum : {m : ℕ} → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => max (f 0) (maximum (Fin.tail f))

/-- The executable bound `B` of Proposition 23.3 uses no field operations. -/
def bound (S : System k d n m) : ℕ :=
  maximum fun i => (S.law i).degree (Sum.elim (fun _ => 1) S.ctx.degrees)

variable [CommSemiring k] (S : System k d n m) {R : Type w} [CommSemiring R] [Algebra k R]

/-- Actual extension of a given observation, tested on the original equations. -/
def IsExtension (z : Fin d → R) (y : Fin n → R) : Prop :=
  S.ctx.rhs (algebraMap k R) z y = y ∧
    ∀ j, (S.law j).value (algebraMap k R) (Sum.elim z y) = 0

/-- Values of all quantities satisfying the original equations. -/
abbrev Model (R : Type w) [CommSemiring R] [Algebra k R] :=
  {p : (Fin d → R) × (Fin n → R) // S.IsExtension p.1 p.2}

/-- The residual `fⱼ` in the free observation ring after triangular elimination. -/
noncomputable def residual (j : Fin m) : MvPolynomial (Fin d) k :=
  (S.law j).value MvPolynomial.C
    (Sum.elim MvPolynomial.X (S.ctx.solve MvPolynomial.C MvPolynomial.X))

end System

/-- The existing relation `y = x^N` with the additional linear Law `y = 0`. -/
def hiddenPower (k : Type u) [One k] (N : ℕ) : System k 1 1 1 where
  ctx := .snoc .empty (.power (.var (.inl 0)) N)
  law _ := .var (.inr 0)

/-- The computation reads through the auxiliary declaration at order seven. -/
theorem hiddenPower_seven (k : Type u) [One k] : (hiddenPower k 7).bound = 7 := rfl

/-- Direct test for the supplemental example of Proposition 23.3 on actual values. -/
theorem hiddenPower_extension_iff [CommSemiring k] {R : Type w} [CommSemiring R] [Algebra k R]
    (N : ℕ) (z y : Fin 1 → R) :
    (hiddenPower k N).IsExtension z y ↔ z 0 ^ N = y 0 ∧ y 0 = 0 := by
  rw [System.IsExtension, funext_iff]
  simp only [Fin.forall_fin_one, hiddenPower, Context.rhs, Fin.cons_zero,
    Expr.value_power _ (map_one _), Expr.value, Sum.elim_inl, Sum.elim_inr]

/-- The origin satisfies the old relation and the new Law for a positive power. -/
theorem hiddenPower_origin (k : Type u) [CommSemiring k] (N : ℕ) (hN : 0 < N) :
    (hiddenPower k N).IsExtension (R := k) 0 0 :=
  (hiddenPower_extension_iff N _ _).mpr ⟨zero_pow hN.ne', rfl⟩

/-- The auxiliary value forced by `x = 1` violates the additional Law. -/
theorem hiddenPower_one (k : Type u) [CommSemiring k] [Nontrivial k] (N : ℕ) :
    ¬ (hiddenPower k N).IsExtension (R := k) 1 1 :=
  fun h => one_ne_zero ((hiddenPower_extension_iff N _ _).mp h).2

open MvPolynomial

/-- Every ordinary polynomial has primitive syntax, so the source language
covers all of the equations allowed by Proposition 23.3. -/
theorem Expr.value_surjective [CommSemiring k] :
    Function.Surjective (Expr.value (k := k) (R := MvPolynomial σ k) C X) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨.const c, rfl⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨.add a b, rfl⟩
  | mul_X p i hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨.mul a (.var i), rfl⟩

/-- Substitution into primitive syntax respects the recursively computed degrees.
The inequalities permit cancellation in sums and products. -/
theorem Expr.totalDegree_value_le [CommSemiring k] {ι : Type w}
    (e : Expr k σ) (x : σ → MvPolynomial ι k) (b : σ → ℕ)
    (hx : ∀ i, (x i).totalDegree ≤ b i) :
    (e.value C x).totalDegree ≤ e.degree b := by
  induction e with
  | const a => exact (totalDegree_C a).le
  | var i => exact hx i
  | add p q hp hq => exact (totalDegree_add _ _).trans (max_le_max hp hq)
  | mul p q hp hq => exact (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)

/-- Each auxiliary bound in Proposition 23.3 remains valid after any translation
of the observation coordinates, which have degree at most one. -/
theorem Context.totalDegree_solve_le [CommSemiring k] (D : Context k d n)
    (z : Fin d → MvPolynomial (Fin d) k) (hz : ∀ i, (z i).totalDegree ≤ 1) :
    ∀ i, (D.solve C z i).totalDegree ≤ D.degrees i := by
  induction D with
  | empty => exact fun i => Fin.elim0 i
  | snoc prev e ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [solve, degrees, Fin.cons_zero]
      exact e.totalDegree_value_le _ _ (fun s => by cases s with
        | inl j => exact hz j
        | inr j => exact ih j)
    · simp only [solve, degrees, Fin.cons_succ]
      exact ih j

/-- Completeness of the finite maximum calculation, including the empty family. -/
theorem System.maximum_le_iff (f : Fin m → ℕ) (b : ℕ) :
    maximum f ≤ b ↔ ∀ i, f i ≤ b := by
  induction m with
  | zero => simp [maximum]
  | succ m ih =>
    rw [maximum, max_le_iff, ih, Fin.forall_fin_succ]
    rfl

/-- Proposition 23.3. The algorithm bounds every residual after substitution,
including the expansion at an arbitrary base point. -/
theorem System.totalDegree_substitution_le [CommSemiring k] (S : System k d n m)
    (z : Fin d → MvPolynomial (Fin d) k) (hz : ∀ i, (z i).totalDegree ≤ 1) (j : Fin m) :
    ((S.law j).value C (Sum.elim z (S.ctx.solve C z))).totalDegree ≤ S.bound := by
  refine ((S.law j).totalDegree_value_le _ (Sum.elim (fun _ => 1) S.ctx.degrees) ?_).trans
    ((maximum_le_iff _ _).mp (le_refl S.bound) j)
  rintro (i | i)
  · exact hz i
  · exact S.ctx.totalDegree_solve_le z hz i

/-- Proposition 23.3. Every formal residual in the free ring has total degree
at most the executable bound, over every field. -/
theorem System.totalDegree_residual_le [CommSemiring k] [Nontrivial k]
    (S : System k d n m) (j : Fin m) : (S.residual j).totalDegree ≤ S.bound :=
  S.totalDegree_substitution_le X (fun i => (totalDegree_X i).le) j

/-- Degree of a variable power used in the supplemental example of (23.2). -/
theorem Expr.degree_power [One k] (b : σ → ℕ) (p : Expr k σ) (N : ℕ) :
    degree b (power p N) = N * degree b p := by
  induction N with
  | zero => rw [power, degree, Nat.zero_mul]
  | succ n ih => rw [power, degree, ih, Nat.succ_mul]

/-- The additional Law in the supplemental example is syntactically linear. -/
theorem hiddenPower_linear (k : Type u) [One k] (N : ℕ) :
    ((hiddenPower k N).law 0).degree (fun _ => 1) = 1 := rfl

/-- Reading the preceding equation changes the required degree bound to `N`. -/
theorem hiddenPower_bound (k : Type u) [One k] (N : ℕ) :
    (hiddenPower k N).bound = N := by
  simp only [System.bound, System.maximum, hiddenPower, Expr.degree, Sum.elim_inr,
    Context.degrees, Fin.cons_zero, Expr.degree_power, Sum.elim_inl, Nat.mul_one,
    Nat.max_zero]

/-- The existing equation in the supplemental example of Proposition 23.3
turns the new Law into the monomial `X^N`. -/
theorem hiddenPower_residual (k : Type u) [CommSemiring k] (N : ℕ) (i : Fin 1) :
    (hiddenPower k N).residual i = X 0 ^ N := by
  simp only [System.residual, hiddenPower, Expr.value, Sum.elim_inr, Context.solve,
    Fin.cons_zero, Expr.value_power _ (map_one _), Sum.elim_inl]

end SHIGURE.FiniteArtin
