import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.BoundedEnumeration
import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.PolynomialNoetherian

/-! # Universal coefficients and specialization in Theorem 24.3

## Implementation notes

A single finite index type numbers three disjoint families of variables. The
explicit equivalence `number` retains the names of the coefficients when
applying the universal property of the polynomial ring. It also lets the
executable substitution use the same exponent vectors as the certificate
search. The universal residual has one set of coefficients. Specialization
will be applied separately to each member of an arbitrary residual family.
-/

namespace SHIGURE.PolynomialDynamics.Universal

open MvPolynomial PolyCode

variable (N m d d₀ : ℕ)

/-- Theorem 24.3. Names of operation coefficients, residual coefficients and states. -/
abbrev Name := (Fin m × Fin N × Index N d) ⊕ Index N d₀ ⊕ Fin N

/-- The number of variables depends only on the four numerical parameters. -/
def arity : ℕ := m * (N * (indices N d).length) + ((indices N d₀).length + N)

/-- A computable indexing of the three disjoint families, with computable inverse. -/
def number : Name N m d d₀ ≃ Fin (arity N m d d₀) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
    finSumFinEquiv).trans finSumFinEquiv

/-- The universal integer polynomial ring `P` of Theorem 24.3. -/
abbrev Ring := MvPolynomial (Fin (arity N m d d₀)) ℤ

/-- The coordinate named by an operation, an output and a monomial index. -/
def a (j : Fin m) (r : Fin N) (i : Index N d) := number N m d d₀ (.inl (j, r, i))

/-- The coordinate of a coefficient in the single universal residual. -/
def b (i : Index N d₀) := number N m d d₀ (.inr (.inl i))

/-- The coordinate named by a state variable. -/
def x (r : Fin N) := number N m d d₀ (.inr (.inr r))

section Expression

variable {N d} {n : ℕ}

/-- The executable polynomial with independent coefficients and the indicated variables. -/
def expression (s : Fin N → Fin n) (c : Index N d → Fin n) : PolyCode n :=
  PolyCode.sum fun i => times (variableCode (c i))
    (monomialAt (fun r => variableCode (s r)) (vector i))

/-- The operation coordinates and residual have the monomial expansion of Theorem 24.3. -/
theorem denote_expression (s : Fin N → Fin n) (c : Index N d → Fin n) :
    denote (expression s c) = ∑ i, X (c i) * ∏ r, X (s r) ^ vector i r := by
  simp only [expression, denote_sum, denote_times, denote_variableCode, denote_monomialAt]

/-- Specializing the coefficient variables recovers every polynomial with the given
degree bound, over arbitrary commutative rings. -/
theorem map_expression {R : Type*} [CommRing R]
    (φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin N) R)
    (s : Fin N → Fin n) (c : Index N d → Fin n) (p : MvPolynomial (Fin N) R)
    (hp : p.totalDegree ≤ d) (hs : ∀ r, φ (X (s r)) = X r)
    (hc : ∀ i, φ (X (c i)) = C (coeff (multi i) p)) :
    φ (denote (expression s c)) = p := by
  rw [denote_expression, map_sum]
  refine Eq.trans ?_ (expansion_eq p hp)
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, hc, map_prod, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [map_pow, hs, multi, exponent_apply]

end Expression

/-- The universal coordinate polynomial for the output `r` of operation `j`. -/
noncomputable def coordinate (j : Fin m) (r : Fin N) : Ring N m d d₀ :=
  denote (expression (x N m d d₀) (a N m d d₀ j r))

/-- Theorem 24.3. Each allowed monomial has its own operation coefficient. -/
theorem coordinate_eq (j : Fin m) (r : Fin N) :
    coordinate N m d d₀ j r =
      ∑ i, X (a N m d d₀ j r i) * ∏ s, X (x N m d d₀ s) ^ vector i s :=
  denote_expression _ _

/-- The substitution list fixes all coefficients and replaces the state coordinates. -/
def opCode (j : Fin m) (v : Fin (arity N m d d₀)) : PolyCode (arity N m d d₀) :=
  match (number N m d d₀).symm v with
  | .inr (.inr r) => expression (x N m d d₀) (a N m d d₀ j r)
  | _ => variableCode v

/-- Substitution coordinates in the universal ring. Their pullback `pull operation j`
is the endomorphism of Theorem 24.3. -/
noncomputable def operation (j : Fin m) (v : Fin (arity N m d d₀)) : Ring N m d d₀ :=
  denote (opCode N m d d₀ j v)

/-- Every operation fixes every operation coefficient, even those of other letters. -/
@[simp] theorem operation_a (j k : Fin m) (r : Fin N) (i : Index N d) :
    operation N m d d₀ j (a N m d d₀ k r i) = X (a N m d d₀ k r i) := by
  simp only [operation, opCode, a, Equiv.symm_apply_apply, denote_variableCode]

/-- Every operation fixes all residual coefficients. -/
@[simp] theorem operation_b (j : Fin m) (i : Index N d₀) :
    operation N m d d₀ j (b N m d d₀ i) = X (b N m d d₀ i) := by
  simp only [operation, opCode, b, Equiv.symm_apply_apply, denote_variableCode]

/-- Each state variable is replaced by the corresponding universal coordinate. -/
@[simp] theorem operation_x (j : Fin m) (r : Fin N) :
    operation N m d d₀ j (x N m d d₀ r) = coordinate N m d d₀ j r := by
  simp only [operation, opCode, coordinate, x, Equiv.symm_apply_apply]

/-- The universal residual used to initialize the executable search. -/
def residualCode : PolyCode (arity N m d d₀) :=
  expression (x N m d d₀) (b N m d d₀)

/-- Theorem 24.3. One universal residual suffices for all finite residual families. -/
noncomputable def residual : Ring N m d d₀ := denote (residualCode N m d d₀)

/-- Each allowed monomial receives its own residual coefficient. -/
theorem residual_eq :
    residual N m d d₀ =
      ∑ i, X (b N m d d₀ i) * ∏ s, X (x N m d d₀ s) ^ vector i s :=
  denote_expression _ _

/-- The universal stage `J_L` is Setting 24.1 applied in the full universal ring. -/
noncomputable def ideal (L : ℕ) : Ideal (Ring N m d d₀) :=
  wordIdeal (operation N m d d₀) (fun _ : Fin 1 => residual N m d d₀) L

section Specialization

variable {N m} {R : Type*} [CommRing R] (op : Fin m → Fin N → MvPolynomial (Fin N) R)
  (g : MvPolynomial (Fin N) R)

/-- Theorem 24.3. The value of each variable under coefficient specialization. -/
noncomputable def assignment : Name N m d d₀ → MvPolynomial (Fin N) R
  | .inl (j, r, i) => C (coeff (multi i) (op j r))
  | .inr (.inl i) => C (coeff (multi i) g)
  | .inr (.inr r) => X r

/-- Theorem 24.3. The ring homomorphism applying all coefficient assignments at once. -/
noncomputable def specialize : Ring N m d d₀ →+* MvPolynomial (Fin N) R :=
  eval₂Hom (Int.castRingHom _) fun i => assignment d d₀ op g ((number N m d d₀).symm i)

/-- A numbered variable specializes to the prescribed value of its name. -/
theorem specialize_number (v : Name N m d d₀) :
    specialize d d₀ op g (X (number N m d d₀ v)) = assignment d d₀ op g v := by
  rw [specialize, eval₂Hom_X', Equiv.symm_apply_apply]

/-- Operation coefficients specialize to constant polynomials. -/
@[simp] theorem specialize_a (j : Fin m) (r : Fin N) (i : Index N d) :
    specialize d d₀ op g (X (a N m d d₀ j r i)) = C (coeff (multi i) (op j r)) :=
  specialize_number d d₀ op g (.inl (j, r, i))

/-- Residual coefficients are assigned using only the selected residual. -/
@[simp] theorem specialize_b (i : Index N d₀) :
    specialize d d₀ op g (X (b N m d d₀ i)) = C (coeff (multi i) g) :=
  specialize_number d d₀ op g (.inr (.inl i))

/-- Specialization preserves the state variables. -/
@[simp] theorem specialize_x (r : Fin N) :
    specialize d d₀ op g (X (x N m d d₀ r)) = X r :=
  specialize_number d d₀ op g (.inr (.inr r))

/-- Theorem 24.3. Specialization of a universal operation recovers the original coordinate. -/
theorem specialize_coordinate (j : Fin m) (r : Fin N) (h : (op j r).totalDegree ≤ d) :
    specialize d d₀ op g (coordinate N m d d₀ j r) = op j r :=
  map_expression _ _ _ _ h (specialize_x d d₀ op g) (specialize_a d d₀ op g j r)

/-- Theorem 24.3. Specialization of the universal residual recovers the selected residual. -/
theorem specialize_residual (h : g.totalDegree ≤ d₀) :
    specialize d d₀ op g (residual N m d d₀) = g :=
  map_expression _ _ _ _ h (specialize_x d d₀ op g) (specialize_b d d₀ op g)

/-- The substitution endomorphisms are intertwined by the coefficient assignments. -/
theorem specialize_pull (hop : ∀ j r, (op j r).totalDegree ≤ d)
    (j : Fin m) (p : Ring N m d d₀) :
    specialize d d₀ op g (pull (operation N m d d₀) j p) =
      pull op j (specialize d d₀ op g p) := by
  let φ := specialize d d₀ op g
  refine hom_eq_hom (φ.comp (pull (operation N m d d₀) j))
    ((pull op j).comp φ) (Subsingleton.elim _ _) ?_ p
  intro i
  obtain ⟨v, rfl⟩ := (number N m d d₀).surjective i
  rw [RingHom.comp_apply, RingHom.comp_apply, pull_X]
  rcases v with ⟨k, r, e⟩ | e | r
  · change φ (operation N m d d₀ j (a N m d d₀ k r e)) = pull op j (φ (X (a N m d d₀ k r e)))
    rw [operation_a, specialize_a, pull_C]
  · change φ (operation N m d d₀ j (b N m d d₀ e)) = pull op j (φ (X (b N m d d₀ e)))
    rw [operation_b, specialize_b, pull_C]
  · change φ (operation N m d d₀ j (x N m d d₀ r)) = pull op j (φ (X (x N m d d₀ r)))
    rw [operation_x, specialize_coordinate _ _ _ _ _ _ (hop j r), specialize_x, pull_X]

/-- Specialization commutes with every word, preserving its order of composition. -/
theorem specialize_wordPull (hop : ∀ j r, (op j r).totalDegree ≤ d)
    (w : List (Fin m)) (p : Ring N m d d₀) :
    specialize d d₀ op g (wordPull (operation N m d d₀) w p) =
      wordPull op w (specialize d d₀ op g p) := by
  induction w generalizing p with
  | nil => rfl
  | cons j w ih => rw [wordPull_cons, ih, specialize_pull _ _ _ _ hop, wordPull_cons]

/-- Every universal finite-stage identity specializes to a stage identity for the
corresponding residual. This works independently for each index, including over rings
with nilpotents. -/
theorem specialize_ideal {q : ℕ} (ρ : Fin q → MvPolynomial (Fin N) R)
    (hop : ∀ j r, (op j r).totalDegree ≤ d) (i : Fin q) (hi : (ρ i).totalDegree ≤ d₀)
    (L : ℕ) :
    Ideal.map (specialize d d₀ op (ρ i)) (ideal N m d d₀ L) ≤ wordIdeal op ρ L := by
  rw [Ideal.map_le_iff_le_comap, ideal, wordIdeal_le_iff]
  intro _ w hw
  rw [Ideal.mem_comap, specialize_wordPull _ _ _ _ hop, specialize_residual _ _ _ _ hi]
  exact mem_wordIdeal op ρ i w hw

end Specialization

end SHIGURE.PolynomialDynamics.Universal
