import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisTermValues
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficients
import Mathlib.Algebra.MvPolynomial.Monad

/-! # All primitive coefficients and degree bounds under basis change

Proposition 7.9(2)'s coefficient formula is extracted from the independently
given natural primitive on its generic algebra. The degree estimate is proved
for arbitrary linear polynomial substitutions, including zero coefficient rings.
-/

universe u
noncomputable section

namespace MvPolynomial

/-- API for linear substitutions: substituting polynomials of degree at most one
never increases total degree, without a nonzero-ring assumption. -/
theorem totalDegree_bind₁_le_of_linear {R : Type u} [CommRing R]
    {σ τ : Type u} (p : MvPolynomial σ R) (v : σ → MvPolynomial τ R)
    (hv : ∀ i, (v i).totalDegree ≤ 1) :
    (bind₁ v p).totalDegree ≤ p.totalDegree := by
  classical
  have mono (d : σ →₀ ℕ) (c : R) :
      (bind₁ v (monomial d c)).totalDegree ≤ d.sum (fun _ e => e) := by
    rw [bind₁_monomial]
    calc
      (C c * ∏ i ∈ d.support, v i ^ d i).totalDegree ≤
          (C c).totalDegree + (∏ i ∈ d.support, v i ^ d i).totalDegree :=
        totalDegree_mul _ _
      _ = (∏ i ∈ d.support, v i ^ d i).totalDegree := by rw [totalDegree_C, zero_add]
      _ ≤ ∑ i ∈ d.support, (v i ^ d i).totalDegree := totalDegree_finset_prod _ _
      _ ≤ ∑ i ∈ d.support, d i := Finset.sum_le_sum (fun i _ =>
        (totalDegree_pow (v i) (d i)).trans (by simpa using Nat.mul_le_mul_left (d i) (hv i)))
      _ = d.sum (fun _ e => e) := rfl
  calc
    (bind₁ v p).totalDegree =
        (∑ d ∈ p.support, bind₁ v (monomial d (coeff d p))).totalDegree := by
      conv_lhs => rw [p.as_sum]
      simp only [map_sum]
    _ ≤ p.totalDegree := totalDegree_finsetSum_le (fun d hd =>
      (mono d (coeff d p)).trans (le_totalDegree hd))

end MvPolynomial

namespace SHIGURE.PolynomialRealizations

open MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R] {sig : Signature.{u}} {m : sig.SortType → ℕ}

namespace PolynomialBasisFamily

/-- The native carrier evaluator is the finite matrix sum on every algebra. -/
theorem natural_app (G : PolynomialBasisFamily R m)
    (S : Type u) [CommRing S] [Algebra R S] (s : sig.SortType)
    (x : Fin (m s) → S) (j : Fin (m s)) :
    G.natural.app S s x j = ∑ k, algebraMap R S (G s j k) * x k := by
  change (∑ k : ULift.{u} (Fin (m s)), algebraMap R S (G s j k.down) * x k.down) = _
  exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)

/-- The original typed input coordinate is replaced by its basis-linear polynomial. -/
def linearSubstitution (G : PolynomialBasisFamily R m) (Γ : List sig.SortType) :
    InputCoordinate m Γ → MvPolynomial (InputCoordinate m Γ) R :=
  fun p => ∑ k, C (G p.1.1 p.2 k) * X ⟨p.1, k⟩

/-- Read one typed scalar coordinate without unfolding the all-algebra construction. -/
theorem inputMap_apply (G : PolynomialBasisFamily R m) (Γ : List sig.SortType)
    (U : Type u) [CommRing U] [Algebra R U] (x : InputCoordinate m Γ → U)
    (p : InputCoordinate m Γ) :
    G.inputMap Γ U x p = G.natural.app U p.1.1 (fun j => x ⟨p.1, j⟩) p.2 := rfl

/-- Generic evaluation of the actual input basis map yields its linear substitution. -/
theorem inputMap_X (G : PolynomialBasisFamily R m) (Γ : List sig.SortType) :
    G.inputMap Γ (MvPolynomial (InputCoordinate m Γ) R) X = G.linearSubstitution Γ := by
  funext p
  rw [inputMap_apply, natural_app, MvPolynomial.algebraMap_eq]
  rfl

/-- Each generic basis coordinate has degree at most one, also over the zero ring. -/
theorem linearSubstitution_degree (G : PolynomialBasisFamily R m) (Γ : List sig.SortType)
    (p : InputCoordinate m Γ) : (G.linearSubstitution Γ p).totalDegree ≤ 1 := by
  classical
  apply totalDegree_finsetSum_le
  intro k _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  have hx : (X (⟨p.1, k⟩ : InputCoordinate m Γ) :
      MvPolynomial (InputCoordinate m Γ) R).totalDegree ≤ 1 := by
    rcases subsingleton_or_nontrivial R with h | h
    · letI := h
      rw [Subsingleton.elim (X (⟨p.1, k⟩ : InputCoordinate m Γ)) 0, totalDegree_zero]
      exact Nat.zero_le _
    · letI := h
      exact (totalDegree_X _).le
  exact hx

/-- Generic extraction gives every coefficient of a conjugated independent primitive. -/
theorem extract_conjugatePrimitive (G : PolynomialBasisFamily R m)
    (Γ : List sig.SortType) (s : sig.SortType)
    (p : NaturalMap R (InputCoordinate m Γ) (ULift.{u} (Fin (m s))))
    (j : Fin (m s)) :
    extract (G.conjugatePrimitive Γ s p) ⟨j⟩ =
      ∑ k, C (G⁻¹ s j k) * bind₁ (G.linearSubstitution Γ) (extract p ⟨k⟩) := by
  change G⁻¹.natural.app (MvPolynomial (InputCoordinate m Γ) R) s
    (fun k => p.app _ (G.inputMap Γ _ X) ⟨k⟩) j = _
  rw [natural_app, inputMap_X]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simpa only [aeval_eq_bind₁] using
    (evaluate_extract_apply p _ (G.linearSubstitution Γ) ⟨k⟩).symm

end PolynomialBasisFamily

/-- Proposition 7.9(2): the full transformed total polynomial, before selecting coefficients. -/
theorem NaturalStructure.changeBasis_total_coefficients (A : NaturalStructure R sig m)
    (G : PolynomialBasisFamily R m) (f : sig.Total) (j : Fin (m (sig.totalArity f).output)) :
    (A.changeBasis G).coefficients.total f j =
      ∑ k, C (G⁻¹ (sig.totalArity f).output j k) *
        bind₁ (G.linearSubstitution (sig.totalArity f).inputs) (A.coefficients.total f k) :=
  G.extract_conjugatePrimitive _ _ (A.total f) j

/-- Proposition 7.9(2): every quantity uses its full typed arity and output basis. -/
theorem NaturalStructure.changeBasis_quantity_coefficients (A : NaturalStructure R sig m)
    (G : PolynomialBasisFamily R m) (q : sig.Quantity)
    (j : Fin (m (sig.quantityArity q).output)) :
    (A.changeBasis G).coefficients.quantity q j =
      ∑ k, C (G⁻¹ (sig.quantityArity q).output j k) *
        bind₁ (G.linearSubstitution (sig.quantityArity q).inputs) (A.coefficients.quantity q k) :=
  G.extract_conjugatePrimitive _ _ (A.quantity q) j

/-- Basis changes preserve the prescribed separate degree bounds of all primitives. -/
theorem NaturalStructure.changeBasis_hasDegreeBounds (A : NaturalStructure R sig m)
    (G : PolynomialBasisFamily R m) (d : PrimitiveDegreeBounds sig)
    (hA : A.HasDegreeBounds d) : (A.changeBasis G).HasDegreeBounds d := by
  have bound {ι : Type u} {n : ℕ} {b : ℕ} (c : Fin n → R)
      (p : Fin n → MvPolynomial ι R) (v : ι → MvPolynomial ι R)
      (hv : ∀ i, (v i).totalDegree ≤ 1) (hp : ∀ k, (p k).totalDegree ≤ b) :
      (∑ k, C (c k) * bind₁ v (p k)).totalDegree ≤ b := by
    apply totalDegree_finsetSum_le
    intro k _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (totalDegree_bind₁_le_of_linear (p k) v hv).trans (hp k)
  constructor
  · intro f j
    apply (mem_restrictTotalDegree _ _ _).2
    rw [A.changeBasis_total_coefficients]
    exact bound _ _ _ (G.linearSubstitution_degree _) (fun k =>
      (mem_restrictTotalDegree _ _ _).1 (hA.1 f k))
  · intro q j
    apply (mem_restrictTotalDegree _ _ _).2
    rw [A.changeBasis_quantity_coefficients]
    exact bound _ _ _ (G.linearSubstitution_degree _) (fun k =>
      (mem_restrictTotalDegree _ _ _).1 (hA.2 q k))

variable [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- The coefficient transformation extends to every original term, including strict binding. -/
theorem NaturalStructure.termPolynomial_changeBasis (A : NaturalStructure R sig m)
    (G : PolynomialBasisFamily R m) {Γ : List sig.SortType} {s : sig.SortType}
    (t : Term sig Γ s) (j : Fin (m s)) :
    (A.changeBasis G).termPolynomial t j =
      ∑ k, C (G⁻¹ s j k) * bind₁ (G.linearSubstitution Γ) (A.termPolynomial t k) := by
  let P := MvPolynomial (InputCoordinate m Γ) R
  let xs : Assignment (fun s => Fin (m s) → P) Γ :=
    (assignmentCoordinatesEquiv m P Γ).symm X
  change t.totalValue ((A.changeBasis G).toStructure P) xs j = _
  rw [A.term_totalValue_changeBasis G t P xs, PolynomialBasisFamily.natural_app]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [← A.termPolynomial_aeval t P (xs.map (G.natural.app P)) k,
    ← PolynomialBasisFamily.inputMap_assignment]
  dsimp only [xs]
  rw [Equiv.apply_symm_apply, PolynomialBasisFamily.inputMap_X, aeval_eq_bind₁]

end SHIGURE.PolynomialRealizations
