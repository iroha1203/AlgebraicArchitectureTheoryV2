import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Setoid.Basic

/-! # Executable integer polynomials for Theorem 24.3

## Implementation notes

The operations on `MvPolynomial` use a noncomputable choice of finite supports.
The search runs on lists of integer monomials with ordinary exponent vectors.
Concatenation and distributive multiplication can leave repeated exponents.
`equal` adds the coefficients at each exponent appearing in either list.
`equiv` identifies the quotient by this comparison with mathlib's polynomial ring.
Theorems about substitution and multiplication transfer computed certificates to
that ring before applying any ideal or specialization argument.
-/

namespace SHIGURE.PolynomialDynamics

/-- Theorem 24.3. Each term stores all `n` exponents and one signed coefficient. -/
abbrev PolyCode (n : ℕ) := List ((Fin n → ℕ) × ℤ)

namespace PolyCode

variable {n k : ℕ}

/-- The exponent vector interpreted as a finitely supported function. -/
noncomputable def exponent (a : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

/-- Interpreting the underlying vector recovers any mathlib multi-index. -/
@[simp] theorem exponent_coe (a : Fin n →₀ ℕ) : exponent a = a :=
  Finsupp.equivFunOnFinite.symm_apply_apply a

/-- Reading one exponent gives its original coordinate. -/
@[simp] theorem exponent_apply (a : Fin n → ℕ) (i : Fin n) : exponent a i = a i := rfl

/-- The comparison map to the ring used for the ideals in Theorem 24.3. -/
noncomputable def denote (p : PolyCode n) : MvPolynomial (Fin n) ℤ :=
  (p.map fun t => MvPolynomial.monomial (exponent t.1) t.2).sum

/-- The empty list denotes the additive identity. -/
@[simp] theorem denote_nil : denote ([] : PolyCode n) = 0 := rfl

/-- A term at the head contributes precisely its indicated monomial. -/
@[simp] theorem denote_cons (a : Fin n → ℕ) (z : ℤ) (p : PolyCode n) :
    denote ((a, z) :: p) = MvPolynomial.monomial (exponent a) z + denote p := by
  simp only [denote, List.map_cons, List.sum_cons]

/-- Concatenation implements addition, including cancellation of equal powers. -/
@[simp] theorem denote_append (p q : PolyCode n) : denote (p ++ q) = denote p + denote q := by
  rw [denote, List.map_append, List.sum_append]
  rfl

/-- Every integer polynomial has a finite code by the monomial expansion. -/
theorem denote_surjective : Function.Surjective (denote (n := n)) := by
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial a z => exact ⟨[(a, z)], by simp⟩
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' ++ q', denote_append _ _⟩

/-- Theorem 24.3. Interpreting codes modulo polynomial equality is lossless. -/
noncomputable def equiv (n : ℕ) :
    Quotient (Setoid.ker (denote (n := n))) ≃ MvPolynomial (Fin n) ℤ :=
  Setoid.quotientKerEquivOfSurjective _ denote_surjective

/-- The comparison equivalence on a representative is the sum of its terms. -/
@[simp] theorem equiv_mk (p : PolyCode n) : equiv n ⟦p⟧ = denote p := rfl

/-- Coefficient of an exponent in an expanded list, adding every occurrence. -/
def coefficient (a : Fin n → ℕ) (p : PolyCode n) : ℤ :=
  (p.map fun t => if t.1 = a then t.2 else 0).sum

/-- Computed coefficients coincide with the coefficients of the comparison map. -/
theorem coefficient_eq (a : Fin n → ℕ) (p : PolyCode n) :
    coefficient a p = MvPolynomial.coeff (exponent a) (denote p) := by
  induction p with
  | nil => simp [coefficient]
  | cons t p ih =>
    rcases t with ⟨b, z⟩
    have e : exponent b = exponent a ↔ b = a :=
      Finsupp.equivFunOnFinite.symm.injective.eq_iff
    rw [denote_cons, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, ← ih]
    simp only [e, coefficient, List.map_cons, List.sum_cons]

/-- Exponents absent from a code require no comparison. -/
private theorem coefficient_of_absent (a : Fin n → ℕ) (p : PolyCode n)
    (h : ∀ t ∈ p, t.1 ≠ a) : coefficient a p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [List.forall_mem_cons] at h
    specialize ih h.2
    simp only [coefficient, List.map_cons, List.sum_cons, if_neg h.1, zero_add] at ih ⊢
    exact ih

/-- Theorem 24.3. Compare all coefficients on the union of the two term lists. -/
def equal (p q : PolyCode n) : Bool :=
  (p ++ q).all fun t => decide (coefficient t.1 p = coefficient t.1 q)

/-- Exact coefficient comparison, in both directions, including terms cancelling to zero. -/
theorem equal_iff (p q : PolyCode n) : equal p q = true ↔ denote p = denote q := by
  simp only [equal, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have same (a : Fin n → ℕ) : coefficient a p = coefficient a q := by
      by_cases ha : ∃ t ∈ p ++ q, t.1 = a
      · obtain ⟨t, ht, rfl⟩ := ha
        exact h t ht
      · have hz (t : (Fin n → ℕ) × ℤ) (ht : t ∈ p ++ q) : t.1 ≠ a :=
          fun he => ha ⟨t, ht, he⟩
        rw [coefficient_of_absent a p (fun t ht => hz t (List.mem_append.mpr (.inl ht))),
          coefficient_of_absent a q (fun t ht => hz t (List.mem_append.mpr (.inr ht)))]
    apply MvPolynomial.ext
    intro b
    simpa only [coefficient_eq, exponent_coe] using same b
  · intro h t _
    rw [coefficient_eq, coefficient_eq, h]

/-- Example 24.5. The comparison accepts cancellation in `(x+1)-1` and rejects
the unchanged translate as a code for `x`. -/
theorem compare_translation :
    let x : PolyCode 1 := [(fun _ => 1, 1)]
    equal (x ++ [(fun _ => 0, 1), (fun _ => 0, -1)]) x = true ∧
      equal (x ++ [(fun _ => 0, 1)]) x = false := by
  decide

/-- Constant polynomial, including the empty variable type. -/
def constant (z : ℤ) : PolyCode n := [(fun _ => 0, z)]

/-- Named variable in the integer polynomial ring. -/
def variableCode (i : Fin n) : PolyCode n := [(fun j => if i = j then 1 else 0, 1)]

/-- The comparison map preserves the integer coefficient inclusion. -/
@[simp] theorem denote_constant (z : ℤ) :
    denote (constant (n := n) z) = MvPolynomial.C z := by
  have h : exponent (fun _ : Fin n => 0) = 0 := Finsupp.ext fun _ => rfl
  simp [constant, h]

/-- A variable code represents the corresponding coordinate. -/
@[simp] theorem denote_variableCode (i : Fin n) :
    denote (variableCode i) = MvPolynomial.X i := by
  have h : exponent (fun j => if i = j then 1 else 0) = Finsupp.single i 1 := by
    ext j
    rw [exponent_apply, Finsupp.single_apply]
  simp only [variableCode, denote_cons, denote_nil, add_zero, h, MvPolynomial.X]

/-- List concatenation of a family of codes implements the corresponding sum. -/
theorem denote_flatMap {α : Type*} (l : List α) (f : α → PolyCode n) :
    denote (l.flatMap f) = (l.map fun i => denote (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, denote_append, ih, List.map_cons, List.sum_cons]

/-- The distributive expansion of the product of two codes. -/
def times (p q : PolyCode n) : PolyCode n :=
  p.flatMap fun a => q.map fun b => (fun i => a.1 i + b.1 i, a.2 * b.2)

/-- Each row of the expansion multiplies by one monomial. -/
private theorem denote_row (a : Fin n → ℕ) (z : ℤ) (q : PolyCode n) :
    denote (q.map fun b => (fun i => a i + b.1 i, z * b.2)) =
      MvPolynomial.monomial (exponent a) z * denote q := by
  induction q with
  | nil => simp
  | cons b q ih =>
    rcases b with ⟨b, y⟩
    have e : exponent (fun i => a i + b i) = exponent a + exponent b :=
      Finsupp.ext fun _ => rfl
    rw [List.map_cons, denote_cons, denote_cons, mul_add, MvPolynomial.monomial_mul, ih]
    rw [e]

/-- The certificate multiplication transfers to multiplication in the polynomial ring. -/
@[simp] theorem denote_times (p q : PolyCode n) :
    denote (times p q) = denote p * denote q := by
  induction p with
  | nil => simp [times]
  | cons t p ih =>
    rcases t with ⟨a, z⟩
    rw [times, List.flatMap_cons, denote_append, denote_cons, add_mul]
    exact congrArg₂ (· + ·) (denote_row a z q) ih

/-- Powers in a substituted monomial use repeated multiplication. -/
def power (p : PolyCode n) : ℕ → PolyCode n
  | 0 => constant 1
  | k + 1 => times (power p k) p

/-- Interpreting a computed power gives a ring power. -/
@[simp] theorem denote_power (p : PolyCode n) (k : ℕ) : denote (power p k) = denote p ^ k := by
  induction k with
  | zero => simp [power]
  | succ k ih => rw [power, denote_times, ih, pow_succ]

/-- Ordered sum over finitely many variables or generators. -/
def sum (f : Fin k → PolyCode n) : PolyCode n := (List.finRange k).flatMap f

/-- An ordered sum computes the sum indexed by the corresponding finite type. -/
@[simp] theorem denote_sum (f : Fin k → PolyCode n) :
    denote (sum f) = ∑ i, denote (f i) := by
  rw [sum, denote_flatMap, Fin.sum_univ_def]

/-- Ordered product over the coordinates of an exponent vector. -/
def product (f : Fin k → PolyCode n) : PolyCode n :=
  (List.finRange k).foldr (fun i t => times (f i) t) (constant 1)

/-- Simplify the interpretation of a coded product to the finite product of the
interpretations of its factors. The empty product is one, including in dimension zero. -/
@[simp] theorem denote_product (f : Fin k → PolyCode n) :
    denote (product f) = ∏ i, denote (f i) := by
  rw [product, Fin.prod_univ_def]
  induction List.finRange k with
  | nil => simp
  | cons i l ih => rw [List.foldr_cons, denote_times, ih, List.map_cons, List.prod_cons]

/-- Evaluate an unscaled monomial in a family of polynomial codes. -/
def monomialAt (f : Fin k → PolyCode n) (a : Fin k → ℕ) : PolyCode n :=
  product fun i => power (f i) (a i)

/-- Interpreting a monomial evaluated at a polynomial tuple gives the product of powers. -/
@[simp] theorem denote_monomialAt (f : Fin k → PolyCode n) (a : Fin k → ℕ) :
    denote (monomialAt f a) = ∏ i, denote (f i) ^ a i := by
  simp only [monomialAt, denote_product, denote_power]

/-- Theorem 24.3. Compute substitution by expanding each monomial separately. -/
def substitute (f : Fin k → PolyCode n) (p : PolyCode k) : PolyCode n :=
  p.flatMap fun t => times (constant t.2) (monomialAt f t.1)

/-- This is the comparison with the substitution homomorphism used in `pull`. -/
theorem denote_substitute (f : Fin k → PolyCode n) (p : PolyCode k) :
    denote (substitute f p) = MvPolynomial.bind₁ (fun i => denote (f i)) (denote p) := by
  induction p with
  | nil => simp [substitute]
  | cons t p ih =>
    rcases t with ⟨a, z⟩
    have hm : (exponent a).prod (fun i e => denote (f i) ^ e) = ∏ i, denote (f i) ^ a i :=
      Finsupp.prod_fintype _ _ fun _ => pow_zero _
    rw [substitute, List.flatMap_cons, denote_append, denote_cons, map_add,
      MvPolynomial.bind₁_monomial, denote_times, denote_constant, denote_monomialAt]
    exact congrArg₂ (· + ·) (congrArg (MvPolynomial.C z * ·) hm.symm) ih

/-- Example 24.5. The two orders of substituting zero and translating by one
also differ in the executable representation. -/
theorem substitution_order :
    let x := variableCode (0 : Fin 1)
    let f := fun _ : Fin 1 => x ++ constant 1
    let z := fun _ : Fin 1 => constant (n := 1) 0
    equal (substitute z (substitute f x)) (constant 1) = true ∧
      equal (substitute f (substitute z x)) (constant 1) = false := by
  decide

end PolyCode

end SHIGURE.PolynomialDynamics
