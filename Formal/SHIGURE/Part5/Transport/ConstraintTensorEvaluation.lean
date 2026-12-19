import Formal.SHIGURE.Part5.Transport.ConstraintTensor
import Formal.SHIGURE.Part2.Realizations.TensorInputs

/-!
# 構成14.10c　テンソル条件を課した多項式の全代数上での評価

## Implementation notes

係数の消滅から各単項式を入力位置ごとの線形射影の積に分解し、
mathlib の多重線形写像を足し合わせる。これにより第4章のテンソル構造を
各テスト代数上で得る。有限環での関数の一致から多項式の係数を推定すると
異なる多項式を区別できないので、元の形式的な係数と台から出発する。
-/

open SHIGURE.PolynomialRealizations SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.ConstrainedChanges.PolynomialNaturalMaps
open MvPolynomial

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Tensor

section Polynomial

variable {ι : Type u} {r : ι → ℕ} {ν : (Σ i, Fin (r i)) →₀ ℕ}

/-- 入力位置の次数が 1 なら、その位置で使う座標は一つに決まる。 -/
theorem OnePerInput.single (h : OnePerInput ν) (i : ι) :
    ∃ j : Fin (r i), ∀ l, ν ⟨i, l⟩ = Finsupp.single j 1 l := by
  let d : Fin (r i) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun l => ν ⟨i, l⟩)
  have hd : d.sum (fun _ e => e) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact h i
  obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff d).mp hd
  exact ⟨j, fun l => DFunLike.congr_fun hj l⟩

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S] [Finite ι]

/-- 許される単項式は任意の係数代数上で座標射影の積のスカラー倍になる。 -/
private theorem monomial_evaluation (h : OnePerInput ν) (a : R) :
    ∃ F : MultilinearMap S (fun i => Fin (r i) → S) S,
      ∀ x, F x = aeval (fun z => x z.1 z.2) (monomial ν a) := by
  classical
  letI : Fintype ι := Fintype.ofFinite _
  choose j hj using h.single
  let proj (i : ι) : (Fin (r i) → S) →ₗ[S] S := LinearMap.proj (j i)
  refine ⟨algebraMap R S a • (MultilinearMap.mkPiAlgebra S ι S).compLinearMap proj, ?_⟩
  intro x
  rw [MultilinearMap.smul_apply, smul_eq_mul, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma]
  apply congrArg (algebraMap R S a * ·)
  refine Finset.prod_congr rfl ?_
  intro i _
  change x i (j i) = ∏ l, x i l ^ ν ⟨i, l⟩
  rw [Finset.prod_eq_single (j i)]
  · rw [hj, Finsupp.single_eq_same, pow_one]
  · intro l _ hl
    rw [hj, Finsupp.single_eq_of_ne hl, pow_zero]
  · exact fun hn => False.elim (hn (Finset.mem_univ _))

/-- 構成14.10c の入力ごとの次数条件を満たす形式多項式は、
全ての係数代数上で多重線形写像として評価できる。 -/
theorem exists_multilinear (p : MvPolynomial (Σ i, Fin (r i)) R)
    (h : ∀ m ∈ p.support, OnePerInput m) :
    ∃ F : MultilinearMap S (fun i => Fin (r i) → S) S,
      ∀ x, F x = aeval (fun z => x z.1 z.2) p := by
  classical
  choose F hF using fun m : ↥p.support => monomial_evaluation S (h m.val m.property) (coeff m.val p)
  refine ⟨∑ m ∈ p.support.attach, F m, ?_⟩
  intro x
  conv_rhs => rw [p.as_sum, map_sum, ← Finset.sum_attach]
  rw [MultilinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun m _ => hF m x)

end Polynomial

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k} {x : P.RawData R}

/-- 追加方程式を満たす原始操作の形式的な台を、元の次数上限の内外で検査する。 -/
theorem IsTensor.total_support (h : IsTensor x) (v : P.shape.Vertex)
    (f : (P.signature v).Total) (j : Fin (P.rank v ((P.signature v).totalArity f).output)) :
    ∀ m ∈ ((x.vertex v).coefficients.total f j).support, OnePerInput m := by
  intro m hm
  by_contra bad
  apply (mem_support_iff.mp hm)
  by_cases hd : m.sum (fun _ e => e) ≤ (P.degree v).total f
  · exact (boundedPrimitivePolynomialEquiv_total_coeff (P.degree v) (x.coefficients v)
      f j ⟨m, hd⟩).trans (h v (.inl ⟨f, j, m, hd⟩) bad)
  · exact boundedPrimitivePolynomialEquiv_total_coeff_outside (P.degree v)
      (x.coefficients v) f j m hd

/-- 量についても、各出力の全ての非零係数が入力位置ごとの次数条件を満たす。 -/
theorem IsTensor.quantity_support (h : IsTensor x) (v : P.shape.Vertex)
    (q : (P.signature v).Quantity) (j : Fin (P.rank v ((P.signature v).quantityArity q).output)) :
    ∀ m ∈ ((x.vertex v).coefficients.quantity q j).support, OnePerInput m := by
  intro m hm
  by_contra bad
  apply (mem_support_iff.mp hm)
  by_cases hd : m.sum (fun _ e => e) ≤ (P.degree v).quantity q
  · exact (boundedPrimitivePolynomialEquiv_quantity_coeff (P.degree v) (x.coefficients v)
      q j ⟨m, hd⟩).trans (h v (.inr ⟨q, j, m, hd⟩) bad)
  · exact boundedPrimitivePolynomialEquiv_quantity_coeff_outside (P.degree v)
      (x.coefficients v) q j m hd

variable (h : IsTensor x) (v : P.shape.Vertex) (S : Type u) [CommRing S] [Algebra R S]

/-- 構成14.10c の係数条件から、第4章の実際の有限自由テンソル構造を構成する。 -/
def IsTensor.realization (h : IsTensor x) (v : P.shape.Vertex) (S : Type u)
    [CommRing S] [Algebra R S] : TensorStructure S (P.signature v) where
  carrier s := ModuleCat.of S (Fin (P.rank v s) → S)
  total f := MultilinearMap.pi fun j =>
    (exists_multilinear S _ (h.total_support v f j)).choose
  quantity q := MultilinearMap.pi fun j =>
    (exists_multilinear S _ (h.quantity_support v q j)).choose

/-- 原始操作の値は任意のテスト代数上で第7章の元の自然族の値と一致する。 -/
theorem IsTensor.realization_total (f : (P.signature v).Total)
    (a : Assignment (fun s => Fin (P.rank v s) → S) ((P.signature v).totalArity f).inputs) :
    (h.realization v S).total f (fun i => a i.2) = ((x.vertex v).toStructure S).total f a := by
  funext j
  exact ((exists_multilinear S _ (h.total_support v f j)).choose_spec (fun i => a i.2)).trans
    (evaluate_extract_apply ((x.vertex v).total f) S (assignmentCoordinatesEquiv _ S _ a) ⟨j⟩)

/-- 量の値も、同じ係数代数と同じ型付き入力で元の自然族に一致する。 -/
theorem IsTensor.realization_quantity (q : (P.signature v).Quantity)
    (a : Assignment (fun s => Fin (P.rank v s) → S) ((P.signature v).quantityArity q).inputs) :
    (h.realization v S).quantity q (fun i => a i.2) = ((x.vertex v).toStructure S).quantity q a := by
  funext j
  exact ((exists_multilinear S _ (h.quantity_support v q j)).choose_spec (fun i => a i.2)).trans
    (evaluate_extract_apply ((x.vertex v).quantity q) S (assignmentCoordinatesEquiv _ S _ a) ⟨j⟩)

end SHIGURE.Transport.Constraint.Tensor
