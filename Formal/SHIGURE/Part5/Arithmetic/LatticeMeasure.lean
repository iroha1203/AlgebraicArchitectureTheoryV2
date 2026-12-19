import Formal.SHIGURE.Part5.Arithmetic.LatticeIndex

/-!
# 補題C.6　格子体積の基底独立性と有限指数公式

## Implementation notes

添字の取り替えでは Gram 行列の行と列を同時に並べ替える。
同じ実線形包を持つ格子の整数階数は離散性から一致するので、
共通の添字を持つ整数基底を構成して `content_eq_relIndex_mul` を適用できる。
これにより共通の基底数や部分格子の指数の値を別に指定する必要がない。
-/

open Module Matrix Submodule
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- 補題C.6 の `content` 用の補題。本文の実内積空間の有限族について、
添字を全単射で取り替えても体積は変わらない。 -/
theorem content_reindex (v : I → E) (e : J ≃ I) :
    content (fun j => v (e j)) = content v :=
  congrArg Real.sqrt (det_submatrix_equiv_self e (gram ℝ v))

variable [FiniteDimensional ℝ E]

/-- 補題C.6 の `volume` 用の補題。本文の格子の任意の整数基底で体積を計算できる。
有限次元性と離散性から `finBasis` が得られ、基底間の添字の対応は `Basis.indexEquiv` が与える。 -/
theorem volume_eq_content (L : Submodule ℤ E) [DiscreteTopology L] (b : Basis I ℤ L) :
    volume L = content (fun i => (b i : E)) := by
  let c := finBasis ℤ L
  let e := b.indexEquiv c
  rw [volume_eq, ← content_reindex (fun i => (b i : E)) e.symm]
  simpa only [Basis.reindex_apply, AddSubgroup.relIndex_self, Nat.cast_one, one_mul] using
    content_eq_relIndex_mul (M := L) le_rfl c (b.reindex e)

/-- 補題C.6 の格子階数の計算補題。本文の有限次元空間内の格子は離散なので、
整数階数を実線形包の次元で計算できる。 -/
theorem finrank_eq_finrank_span (L : Submodule ℤ E) [DiscreteTopology L] :
    finrank ℤ L = finrank ℝ (span ℝ (L : Set E)) := by
  have hd : DiscreteTopology (span ℤ (L : Set E)) := by
    rw [Submodule.span_eq]
    infer_instance
  have hr := (Real.finrank_eq_int_finrank_of_discrete hd).symm
  rw [Set.finrank, Set.finrank, Submodule.span_eq] at hr
  exact hr

/-- 補題C.6 の有限指数公式。本文の格子の包含と実線形包の一致から
同じ階数の整数基底を構成し、部分格子の体積を指数倍として求める。 -/
theorem volume_eq_relIndex_mul {M L : Submodule ℤ E} [DiscreteTopology M] [DiscreteTopology L]
    (h : M ≤ L) (hs : span ℝ (M : Set E) = span ℝ (L : Set E)) :
    volume M = (M.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) * volume L := by
  have hr : finrank ℤ M = finrank ℤ L := by
    rw [finrank_eq_finrank_span M, finrank_eq_finrank_span L, hs]
  let b := finBasisOfFinrankEq ℤ M hr
  rw [volume_eq_content M b, volume_eq L]
  exact content_eq_relIndex_mul h b (finBasis ℤ L)

end SHIGURE.IntegerRegulator.Lattice
