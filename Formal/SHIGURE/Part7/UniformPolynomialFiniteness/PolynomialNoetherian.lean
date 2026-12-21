import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.List.Induction
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Polynomial operations, residual ideals and the ascending chain condition

## Implementation notes

Setting 24.1 uses `σ = Fin N`. Allowing arbitrary variable names also covers the
universal coefficient and state variables of Theorem 24.3 in the same substitution API.
The degree bounds enter only in specialization. The operation and residual families
are ordinary polynomials, so the constructions retain their meaning before imposing
bounds or evaluating at points. Pointwise equality alone can lose information about
the defining ideal, as in Example 24.6.
-/

namespace SHIGURE.PolynomialDynamics

open MvPolynomial

noncomputable section

variable {σ R S : Type*} [CommRing R] [CommRing S] {m q : ℕ}
  (op : Fin m → σ → MvPolynomial σ R) (ρ : Fin q → MvPolynomial σ R)

/-- Setting 24.1. The pullback along one named operation acts by polynomial substitution. -/
def pull (j : Fin m) : MvPolynomial σ R →+* MvPolynomial σ R :=
  (bind₁ (op j)).toRingHom

/-- On each state coordinate, `pull` reduces to the given coordinate polynomial. -/
@[simp] theorem pull_X (j : Fin m) (r : σ) : pull op j (X r) = op j r :=
  bind₁_X_right _ _

/-- Coefficients of Setting 24.1 remain unchanged under `pull`. -/
@[simp] theorem pull_C (j : Fin m) (c : R) : pull op j (C c) = C c :=
  bind₁_C_right _ _

/-- Setting 24.1. Read a word from the left when pulling back a residual. -/
def wordPull : List (Fin m) → MvPolynomial σ R →+* MvPolynomial σ R
  | [] => RingHom.id _
  | j :: w => (wordPull w).comp (pull op j)

/-- The empty word acts identically on polynomials. -/
@[simp] theorem wordPull_nil (p : MvPolynomial σ R) : wordPull op [] p = p := rfl

/-- A leading letter acts first on the residual. -/
theorem wordPull_cons (j : Fin m) (w : List (Fin m)) (p : MvPolynomial σ R) :
    wordPull op (j :: w) p = wordPull op w (pull op j p) := rfl

/-- Setting 24.1. The order of composition reverses upon pullback. -/
theorem wordPull_append (v w : List (Fin m)) (p : MvPolynomial σ R) :
    wordPull op (v ++ w) p = wordPull op w (wordPull op v p) := by
  induction v generalizing p with
  | nil => rfl
  | cons j v ih => exact ih (pull op j p)

/-- Extending the word on the right applies one substitution to the result. -/
theorem wordPull_append_singleton (w : List (Fin m)) (j : Fin m) (p : MvPolynomial σ R) :
    wordPull op (w ++ [j]) p = pull op j (wordPull op w p) :=
  wordPull_append op w [j] p

/-- Setting 24.1. The ideal of all residuals along words of length at most `L`. -/
def wordIdeal (L : ℕ) : Ideal (MvPolynomial σ R) :=
  Ideal.span {p | ∃ i w, List.length w ≤ L ∧ wordPull op w (ρ i) = p}

/-- Theorem 24.3. The residual ideal with no restriction on the word. -/
def allIdeal : Ideal (MvPolynomial σ R) :=
  Ideal.span {p | ∃ i w, wordPull op w (ρ i) = p}

/-- Testing containment of `wordIdeal` only requires the bounded residuals. -/
theorem wordIdeal_le_iff {L : ℕ} {K : Ideal (MvPolynomial σ R)} :
    wordIdeal op ρ L ≤ K ↔ ∀ i w, List.length w ≤ L → wordPull op w (ρ i) ∈ K := by
  rw [wordIdeal, Ideal.span_le]
  exact ⟨fun h i w hw => h ⟨i, w, hw, rfl⟩, by
    rintro h _ ⟨i, w, hw, rfl⟩
    exact h i w hw⟩

/-- A bounded residual is among the generators of its stage. -/
theorem mem_wordIdeal {L : ℕ} (i : Fin q) (w : List (Fin m)) (h : w.length ≤ L) :
    wordPull op w (ρ i) ∈ wordIdeal op ρ L :=
  (wordIdeal_le_iff op ρ).mp le_rfl i w h

/-- Example 24.5 with `a = b = c = 1` and `e = 0`. In the integer polynomial
ring the empty word contributes `x`, but the translated residual is new. -/
theorem translation_residual :
    let f : Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℤ := fun _ r => X r + 1
    let g : Fin 1 → MvPolynomial (Fin 1) ℤ := fun _ => X 0
    g 0 ∈ wordIdeal f g 0 ∧ wordPull f [0] (g 0) ∉ wordIdeal f g 0 ∧
      wordPull f [0] (g 0) ∈ wordIdeal f g 1 := by
  intro f g
  refine ⟨mem_wordIdeal f g 0 [] le_rfl, ?_, mem_wordIdeal f g 0 [0] le_rfl⟩
  have h : wordIdeal f g 0 ≤ RingHom.ker (eval (fun _ => (0 : ℤ))) := by
    apply (wordIdeal_le_iff _ _).mpr
    intro i w hw
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    exact RingHom.mem_ker.mpr (eval_X _)
  intro hmem
  have e := RingHom.mem_ker.mp (h hmem)
  simp [g, wordPull_cons, f] at e

/-- Two affine maps from Example 24.5, translation and the constant zero map,
give distinct pullbacks in the two possible orders. -/
theorem translation_zero_order :
    let f : Fin 2 → Fin 1 → MvPolynomial (Fin 1) ℤ :=
      fun j r => if j = 0 then X r + 1 else 0
    wordPull f [0, 1] (X 0) = 1 ∧ wordPull f [1, 0] (X 0) ≠ 1 := by
  intro f
  simp [wordPull_cons, f]

section TestAlgebras

variable [Algebra R S]

/-- Setting 24.1. The operation on test points reads the rightmost letter first. -/
def wordAction : List (Fin m) → (σ → S) → σ → S
  | [], x => x
  | j :: w, x => fun r => aeval (wordAction w x) (op j r)

/-- The empty word fixes every test point. -/
@[simp] theorem wordAction_nil (x : σ → S) : wordAction op [] x = x := rfl

/-- The first letter acts on the point obtained from the rest of the word. -/
theorem wordAction_cons (j : Fin m) (w : List (Fin m)) (x : σ → S) (r : σ) :
    wordAction op (j :: w) x r = aeval (wordAction op w x) (op j r) := rfl

/-- Setting 24.1. Concatenation is composition in the indicated order on every test algebra. -/
theorem wordAction_append (v w : List (Fin m)) (x : σ → S) :
    wordAction op (v ++ w) x = wordAction op v (wordAction op w x) := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    funext r
    rw [List.cons_append, wordAction_cons, ih, wordAction_cons]

/-- Every word action of Setting 24.1 is natural for algebra homomorphisms. -/
theorem wordAction_natural {T : Type*} [CommRing T] [Algebra R T] (φ : S →ₐ[R] T)
    (w : List (Fin m)) (x : σ → S) :
    φ ∘ wordAction op w x = wordAction op w (φ ∘ x) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext r
    rw [Function.comp_apply, wordAction_cons, comp_aeval_apply, wordAction_cons]
    exact congrArg (fun y : σ → T => aeval y (op j r)) ih

/-- Setting 24.1. Evaluation of the pulled-back polynomial agrees with evaluation
after acting on the test point, with no assumption on nilpotent elements. -/
theorem aeval_wordPull (w : List (Fin m)) (x : σ → S) (p : MvPolynomial σ R) :
    aeval x (wordPull op w p) = aeval (wordAction op w x) p := by
  induction w generalizing p with
  | nil => rfl
  | cons j w ih =>
    rw [wordPull_cons, ih]
    exact aeval_bind₁ _ _ _

end TestAlgebras

/-- The unrestricted ideal is tested on every word. -/
theorem allIdeal_le_iff {K : Ideal (MvPolynomial σ R)} :
    allIdeal op ρ ≤ K ↔ ∀ i w, wordPull op w (ρ i) ∈ K := by
  rw [allIdeal, Ideal.span_le]
  exact ⟨fun h i w => h ⟨i, w, rfl⟩, by
    rintro h _ ⟨i, w, rfl⟩
    exact h i w⟩

/-- A word of arbitrary length contributes a generator to the unrestricted ideal. -/
theorem mem_allIdeal (i : Fin q) (w : List (Fin m)) :
    wordPull op w (ρ i) ∈ allIdeal op ρ :=
  (allIdeal_le_iff op ρ).mp le_rfl i w

/-- The ideals in Setting 24.1 form an ascending sequence. -/
theorem wordIdeal_mono : Monotone (wordIdeal op ρ) := by
  intro L M h
  exact (wordIdeal_le_iff _ _).mpr fun i w hw => mem_wordIdeal _ _ i w (hw.trans h)

/-- Every finite stage is contained in the unrestricted ideal. -/
theorem wordIdeal_le_allIdeal (L : ℕ) : wordIdeal op ρ L ≤ allIdeal op ρ :=
  (wordIdeal_le_iff _ _).mpr fun i w _ => mem_allIdeal _ _ i w

/-- Stage zero consists precisely of the original residuals and their multiples and sums. -/
theorem wordIdeal_zero : wordIdeal op ρ 0 = Ideal.span (Set.range ρ) := by
  apply le_antisymm
  · apply (wordIdeal_le_iff _ _).mpr
    intro i w hw
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    exact Ideal.subset_span (Set.mem_range_self i)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_wordIdeal _ _ i [] le_rfl

/-- One pullback sends a finite stage into the next stage. -/
theorem map_wordIdeal_le_succ (L : ℕ) (j : Fin m) :
    Ideal.map (pull op j) (wordIdeal op ρ L) ≤ wordIdeal op ρ (L + 1) := by
  rw [Ideal.map_le_iff_le_comap, wordIdeal_le_iff]
  intro i w hw
  rw [Ideal.mem_comap, ← wordPull_append_singleton]
  exact mem_wordIdeal _ _ i _ (by simpa using Nat.succ_le_succ hw)

/-- Setting 24.1 and Theorem 24.4. The ideal of the scheme-theoretic intersection
with all one-letter inverse images is exactly the next stage. -/
theorem wordIdeal_succ (L : ℕ) :
    wordIdeal op ρ (L + 1) = wordIdeal op ρ L ⊔
      ⨆ j, Ideal.map (pull op j) (wordIdeal op ρ L) := by
  refine le_antisymm ?_ (sup_le (wordIdeal_mono op ρ (Nat.le_succ L))
    (iSup_le (map_wordIdeal_le_succ op ρ L)))
  apply (wordIdeal_le_iff _ _).mpr
  intro i w hw
  induction w using List.reverseRecOn with
  | nil => exact Ideal.mem_sup_left (mem_wordIdeal op ρ i [] (Nat.zero_le L))
  | append_singleton w j _ =>
    have h : w.length ≤ L := by simpa using hw
    rw [wordPull_append_singleton]
    exact Ideal.mem_sup_right (Ideal.mem_iSup_of_mem j
      (Ideal.mem_map_of_mem _ (mem_wordIdeal op ρ i w h)))

/-- Theorem 24.4. The ideal of every invariant closed subscheme satisfying the
initial residuals contains every pulled-back residual. -/
theorem allIdeal_le_of_stable {K : Ideal (MvPolynomial σ R)} (h₀ : wordIdeal op ρ 0 ≤ K)
    (h : ∀ j, Ideal.map (pull op j) K ≤ K) : allIdeal op ρ ≤ K := by
  apply (allIdeal_le_iff _ _).mpr
  intro i w
  induction w using List.reverseRecOn with
  | nil => exact h₀ (mem_wordIdeal _ _ i [] le_rfl)
  | append_singleton w j ih =>
    rw [wordPull_append_singleton]
    exact h j (Ideal.mem_map_of_mem _ ih)

/-- All words remain in the unrestricted ideal after a further letter. -/
theorem map_allIdeal_le (j : Fin m) :
    Ideal.map (pull op j) (allIdeal op ρ) ≤ allIdeal op ρ := by
  rw [Ideal.map_le_iff_le_comap, allIdeal_le_iff]
  intro i w
  rw [Ideal.mem_comap, ← wordPull_append_singleton]
  exact mem_allIdeal _ _ _ _

/-- Once two consecutive ideals agree, all words are generated at the first of them. -/
theorem allIdeal_eq_of_succ {L : ℕ} (h : wordIdeal op ρ (L + 1) = wordIdeal op ρ L) :
    allIdeal op ρ = wordIdeal op ρ L := by
  refine le_antisymm (allIdeal_le_of_stable _ _ (wordIdeal_mono _ _ (Nat.zero_le L)) ?_)
    (wordIdeal_le_allIdeal _ _ _)
  exact fun j => (map_wordIdeal_le_succ op ρ L j).trans h.le

/-- All later stages agree with any stage already generating all words. -/
theorem wordIdeal_eq_of_allIdeal_eq {B L : ℕ}
    (h : allIdeal op ρ = wordIdeal op ρ B) (hL : B ≤ L) :
    wordIdeal op ρ B = wordIdeal op ρ L :=
  le_antisymm (wordIdeal_mono _ _ hL) ((wordIdeal_le_allIdeal _ _ _).trans h.le)

section Coefficients

variable (φ : R →+* S)

/-- Coefficient change can only remove monomials, so every input degree bound persists. -/
theorem totalDegree_map_le (p : MvPolynomial σ R) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_le fun _ ha => le_totalDegree (support_map_subset φ p ha)

/-- Change coefficients in each operation coordinate before or after a single substitution. -/
theorem map_pull (j : Fin m) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (pull op j p) =
      pull (fun i r => MvPolynomial.map φ (op i r)) j (MvPolynomial.map φ p) :=
  map_bind₁ _ _ _

/-- Every order of composition is preserved by arbitrary coefficient change. -/
theorem map_wordPull (w : List (Fin m)) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (wordPull op w p) =
      wordPull (fun i r => MvPolynomial.map φ (op i r)) w (MvPolynomial.map φ p) := by
  induction w generalizing p with
  | nil => rfl
  | cons j w ih => rw [wordPull_cons, ih, map_pull, wordPull_cons]

/-- Theorem 24.4. The defining ideal at each stage commutes with coefficient change. -/
theorem map_wordIdeal (L : ℕ) :
    Ideal.map (MvPolynomial.map φ) (wordIdeal op ρ L) =
      wordIdeal (fun i r => MvPolynomial.map φ (op i r))
        (fun i => MvPolynomial.map φ (ρ i)) L := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, wordIdeal_le_iff]
    intro i w hw
    rw [Ideal.mem_comap, map_wordPull]
    exact mem_wordIdeal _ (fun i => MvPolynomial.map φ (ρ i)) i w hw
  · apply (wordIdeal_le_iff _ _).mpr
    intro i w hw
    rw [← map_wordPull]
    exact Ideal.mem_map_of_mem _ (mem_wordIdeal op ρ i w hw)

end Coefficients

/-- Theorem 24.3 with no residuals. The unrestricted ideal is zero. -/
theorem allIdeal_no_residuals (g : Fin 0 → MvPolynomial σ R) : allIdeal op g = ⊥ := by
  exact eq_bot_iff.mpr ((allIdeal_le_iff _ _).mpr fun i => Fin.elim0 i)

/-- Theorem 24.3 with no residuals. Every finite stage is already zero. -/
theorem wordIdeal_no_residuals (g : Fin 0 → MvPolynomial σ R) (L : ℕ) :
    wordIdeal op g L = ⊥ :=
  eq_bot_iff.mpr ((wordIdeal_le_allIdeal _ _ _).trans (allIdeal_no_residuals _ _).le)

/-- Theorem 24.3 with no operations. The only word contributes the initial residuals. -/
theorem allIdeal_no_operations (f : Fin 0 → σ → MvPolynomial σ R) :
    allIdeal f ρ = Ideal.span (Set.range ρ) := by
  rw [← wordIdeal_zero f ρ]
  exact le_antisymm (allIdeal_le_of_stable _ _ le_rfl fun j => Fin.elim0 j)
    (wordIdeal_le_allIdeal _ _ _)

/-- Lemma 24.2(1). Finite generation for submodules of any finite module,
in particular every finite free module, over the given Noetherian ring. -/
theorem submodule_fg [IsNoetherianRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] (A : Submodule R M) :
    ∃ (n : ℕ) (s : Fin n → M), Submodule.span R (Set.range s) = A :=
  Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian A)

/-- Lemma 24.2(2). Hilbert's basis theorem, with the ideal finite generation
formulation also available through the resulting ring instance. -/
theorem polynomial_noetherian (A : Type*) [CommRing A] [IsNoetherianRing A] :
    IsNoetherianRing (Polynomial A) ∧ ∀ I : Ideal (Polynomial A),
      ∃ (n : ℕ) (s : Fin n → Polynomial A), Ideal.span (Set.range s) = I := by
  haveI : IsNoetherianRing (Polynomial A) := Polynomial.isNoetherianRing
  exact ⟨inferInstance, fun I => submodule_fg I⟩

/-- Lemma 24.2(3). Every increasing chain in an integer polynomial ring on a
finite set of variables reaches its union at a finite stage. -/
theorem integer_ideal_stabilizes [Finite σ] (J : ℕ → Ideal (MvPolynomial σ ℤ))
    (h : Monotone J) : ∃ b, ∀ L, b ≤ L → J b = J L :=
  (monotone_stabilizes_iff_noetherian (R := MvPolynomial σ ℤ) (M := MvPolynomial σ ℤ)).mpr
    inferInstance ⟨J, h⟩

end

end SHIGURE.PolynomialDynamics
