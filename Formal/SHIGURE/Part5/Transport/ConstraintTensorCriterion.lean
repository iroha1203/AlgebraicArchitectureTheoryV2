import Formal.SHIGURE.Part5.Transport.ConstraintTensorEvaluation
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff

/-!
# 構成14.10c　全係数代数での多重線形性の判定

## Implementation notes

各位置の斉次性を汎用入力で検査する。変数と独立なスカラーを一つ追加し、
その一次の係数を比較するので、基礎環が有限でも零因子があってもよい。
この逆向きの判定により、テンソル記録の追加方程式が多重線形な操作を除外しないと分かる。
-/

open SHIGURE.PolynomialRealizations SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.ConstrainedChanges.PolynomialNaturalMaps
open MvPolynomial

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Tensor

section Scaling

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type u} {r : ι → ℕ} [Fintype ι]

/-- 位置ごとに変数を定数倍すると、単項式の係数はその位置での次数の冪だけ変わる。 -/
private theorem scale_monomial (c : ι → A) (m : (Σ i, Fin (r i)) →₀ ℕ) (a : R) :
    aeval (fun z => C (c z.1) * X z) (monomial m a) =
      monomial m (algebraMap R A a * ∏ i, c i ^ ∑ j, m ⟨i, j⟩) := by
  rw [aeval_monomial, MvPolynomial.algebraMap_apply, monomial_eq, map_mul, mul_assoc]
  simp only [mul_pow, Finsupp.prod_mul]
  apply congrArg (C (algebraMap R A a) * ·)
  apply congrArg (· * (m.prod fun z n => X z ^ n : MvPolynomial _ A))
  rw [Finsupp.prod_pow, Fintype.prod_sigma, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow]
  exact Finset.prod_pow_eq_pow_sum Finset.univ (fun j => m ⟨i, j⟩) (C (c i))

/-- 汎用入力を定数倍しても異なる単項式は混ざらない。 -/
private theorem scale_coeff (c : ι → A) (p : MvPolynomial (Σ i, Fin (r i)) R)
    (m : (Σ i, Fin (r i)) →₀ ℕ) (hm : m ∈ p.support) :
    coeff m (aeval (fun z => C (c z.1) * X z) p) =
      algebraMap R A (coeff m p) * ∏ i, c i ^ ∑ j, m ⟨i, j⟩ := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  rw [Finset.sum_eq_single_of_mem m hm]
  · rw [scale_monomial, coeff_monomial, if_pos rfl]
  · intro n _ hn
    rw [scale_monomial, coeff_monomial, if_neg hn]

/-- 多重線形写像が与える位置ごとの斉次性を非零係数ごとに取り出す。 -/
private theorem scaling (c : ι → A) (p : MvPolynomial (Σ i, Fin (r i)) R)
    (F : MultilinearMap (MvPolynomial (Σ i, Fin (r i)) A)
      (fun i => Fin (r i) → MvPolynomial (Σ i, Fin (r i)) A)
      (MvPolynomial (Σ i, Fin (r i)) A))
    (hF : ∀ x, F x = aeval (fun z => x z.1 z.2) p)
    (m : (Σ i, Fin (r i)) →₀ ℕ) (hm : m ∈ p.support) :
    algebraMap R A (coeff m p) * (∏ i, c i ^ ∑ j, m ⟨i, j⟩) =
      algebraMap R A (coeff m p) * ∏ i, c i := by
  have e := F.map_smul_univ (fun i => C (c i)) (fun i j => X ⟨i, j⟩)
  rw [hF, hF, smul_eq_mul, ← map_prod] at e
  change aeval (fun z => C (c z.1) * X z) p = C (∏ i, c i) * aeval X p at e
  have unscaled : coeff m (aeval (X : _ → MvPolynomial (Σ i, Fin (r i)) A) p) =
      algebraMap R A (coeff m p) := by
    simpa only [map_one, one_mul, one_pow, Finset.prod_const_one, mul_one] using
      scale_coeff (fun _ => (1 : A)) p m hm
  rw [← scale_coeff c p m hm, e, coeff_C_mul, unscaled, mul_comm]

end Scaling

/-- 構成14.10c の形式的な次数条件と全係数代数上の多重線形性は同値である。 -/
theorem support_iff_multilinear {R : Type u} [CommRing R] {ι : Type u} [Finite ι]
    {r : ι → ℕ} (p : MvPolynomial (Σ i, Fin (r i)) R) :
    (∀ m ∈ p.support, OnePerInput m) ↔
      ∀ (S : Type u) [CommRing S] [Algebra R S],
        ∃ F : MultilinearMap S (fun i => Fin (r i) → S) S,
          ∀ x, F x = aeval (fun z => x z.1 z.2) p := by
  classical
  refine ⟨fun h S _ _ => exists_multilinear S p h, ?_⟩
  intro h m hm i
  letI : Fintype ι := Fintype.ofFinite _
  let c (l : ι) : Polynomial R := if l = i then Polynomial.X else 1
  obtain ⟨F, hF⟩ := h (MvPolynomial (Σ l, Fin (r l)) (Polynomial R))
  have e := scaling c p F hF m hm
  have power : (∏ l, c l ^ ∑ j, m ⟨l, j⟩) = Polynomial.X ^ ∑ j, m ⟨i, j⟩ := by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [c]
    · intro l _ hl
      simp [c, hl]
  have scalar : (∏ l, c l) = Polynomial.X := by simp [c]
  rw [power, scalar] at e
  have eq : (Polynomial.C (coeff m p) * Polynomial.X ^ ∑ j, m ⟨i, j⟩).coeff 1 =
      (Polynomial.C (coeff m p) * Polynomial.X).coeff 1 :=
    congrArg (fun f : Polynomial R => f.coeff 1) e
  by_contra bad
  rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm bad),
    Polynomial.coeff_C_mul_X, if_pos rfl] at eq
  exact (mem_support_iff.mp hm) eq.symm

end SHIGURE.Transport.Constraint.Tensor
