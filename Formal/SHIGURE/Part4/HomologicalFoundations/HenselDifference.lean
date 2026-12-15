import Formal.SHIGURE.Part4.HomologicalFoundations.HenselSystems
import Mathlib.Tactic.Ring

/-!
# Difference matrix and uniqueness (Appendix C.9, Lemma C.12)

Implementation notes. Induction on polynomials produces an exact difference
formula with coefficients congruent to the partial derivatives. The same
formula works both for the maximal ideal and for its powers.
-/

noncomputable section
namespace SHIGURE.SimpleRoot

open MvPolynomial IsLocalRing Matrix
universe u v
variable {R : Type u} [CommRing R] {ι : Type v} [IsLocalRing R] [Fintype ι] [DecidableEq ι]

omit [IsLocalRing R] in
/-- C.12, differences of evaluations are linear combinations of coordinate
differences with coefficients congruent to the partial derivatives. -/
theorem difference_row (p : MvPolynomial ι R) (a b : ι → R)
    {I : Ideal R} (h : ∀ j, a j - b j ∈ I) :
    ∃ c : ι → R, eval a p - eval b p = ∑ j, c j * (a j - b j) ∧
      ∀ j, c j - eval b (pderiv j p) ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨c, hc, hc'⟩ := hp
    obtain ⟨d, hd, hd'⟩ := hq
    refine ⟨c+d, ?_, fun j => ?_⟩
    · simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hc, ← hd]
      ring
    · simp only [Pi.add_apply, map_add, add_sub_add_comm]
      exact I.add_mem (hc' j) (hd' j)
  | mul_X p i hp =>
    obtain ⟨c, hc, hc'⟩ := hp
    refine ⟨fun j => c j * a i + if i = j then eval b p else 0, ?_, fun j => ?_⟩
    · simp only [map_mul, eval_X, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have he : (∑ j, c j * a i * (a j - b j)) = (eval a p - eval b p) * a i := by
        rw [hc, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [he]
      ring
    · have he : c j * a i - b i * eval b (pderiv j p) ∈ I := by
        rw [show c j * a i - b i * eval b (pderiv j p) =
          c j * (a i - b i) + b i * (c j - eval b (pderiv j p)) by ring]
        exact I.add_mem (I.mul_mem_left _ (h i)) (I.mul_mem_left _ (hc' j))
      by_cases hij : i = j
      · subst i
        simpa [Derivation.leibniz, add_comm, add_sub_add_comm, smul_eq_mul] using he
      · simpa [Derivation.leibniz, hij, pderiv_X_of_ne hij, smul_eq_mul] using he


omit [IsLocalRing R] in
/-- C.12, the difference matrix H(a,b) for a square system. The congruence
holds for arbitrary ideals, including the powers used by Newton iteration. -/
theorem difference_matrix (F : ι → MvPolynomial ι R) (a b : ι → R)
    {I : Ideal R} (h : ∀ j, a j - b j ∈ I) :
    ∃ H : Matrix ι ι R, value F a - value F b = H *ᵥ (a-b) ∧
      ∀ i j, H i j - jacobian F b i j ∈ I := by
  choose row eq mem using fun i => difference_row (F i) a b h
  exact ⟨Matrix.of row, funext eq, mem⟩

omit [IsLocalRing R] in
/-- The error left after linearization is quadratic in the coordinate ideal. -/
theorem taylor_error (F : ι → MvPolynomial ι R) (a b : ι → R)
    {I : Ideal R} (h : ∀ j, a j - b j ∈ I) (i : ι) :
    (value F a - value F b - jacobian F b *ᵥ (a - b)) i ∈ I^2 := by
  obtain ⟨H, he, hm⟩ := difference_matrix F a b h
  rw [he, ← Matrix.sub_mulVec, Matrix.mulVec, dotProduct, pow_two]
  exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_mul (hm i j) (h j)

/-- C.12, the difference matrix is invertible for two lifts of the same
simple residue vector, so equality of the outputs forces equality of lifts. -/
theorem unique (F : ι → MvPolynomial ι R) (a b : ι → R)
    (h : residue R ∘ a = residue R ∘ b) (hd : IsUnit (jacobian F b).det)
    (he : value F a = value F b) : a = b := by
  have hI (j : ι) : a j - b j ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact congrFun h j
  obtain ⟨H, eq, hm⟩ := difference_matrix F a b hI
  have e : (residue R).mapMatrix H = (residue R).mapMatrix (jacobian F b) := by
    ext i j
    exact sub_eq_zero.mp ((map_sub (residue R) _ _).symm.trans
      ((residue_eq_zero_iff _).mpr (hm i j)))
  have hu : IsUnit H.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, e, ← RingHom.map_det,
      residue_ne_zero_iff_isUnit]
    exact hd
  have hz : H *ᵥ (a-b) = 0 := by rw [← eq, he, sub_self]
  have hz' := congrArg (fun x => H⁻¹ *ᵥ x) hz
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hu,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hz'
  exact sub_eq_zero.mp hz'

end SHIGURE.SimpleRoot
