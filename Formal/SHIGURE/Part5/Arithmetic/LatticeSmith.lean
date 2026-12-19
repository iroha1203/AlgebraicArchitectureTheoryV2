import Formal.SHIGURE.Part5.Arithmetic.LatticeSaturated

/-!
# 付録 C.6　整数対角化による飽和性の判定

## Implementation notes

補題C.6 の部分格子は全体より階数が小さくてもよい。そこで同階数の場合に限る
`smithNormalFormCoeffs` を避け、`Submodule.smithNormalForm` が返す基底間の
埋め込みを使う。添字の像の外にある座標は部分格子上で零になり、対角係数は
部分格子の基底に対応する非零成分だけを走る。
-/

open Module Submodule
namespace SHIGURE.IntegerRegulator.Lattice

variable {M : Type*} [AddCommGroup M]

/-- 付録 C.6 冒頭の整数対角化に関する API 補題。Smith 標準形の各対角係数は
部分群の基底ベクトルに対応するため、非零性は基底の性質だけから従う。 -/
theorem smith_coeff_ne_zero {N : Submodule ℤ M} {I : Type*} {n : ℕ}
    (s : Basis.SmithNormalForm N I n) (i : Fin n) : s.a i ≠ 0 := by
  intro hi
  apply s.bN.ne_zero i
  apply Subtype.coe_injective
  change (s.bN i : M) = 0
  rw [s.snf, hi, zero_smul]

/-- 付録 C.6 冒頭の有限生成自由群とその部分群に対する飽和性の判定。
有限生成性と自由性から `finBasis` で整数基底を取り、Smith 標準形の存在と
対角係数の非零性はそれぞれ `Submodule.smithNormalForm` と `smith_coeff_ne_zero` で得る。 -/
theorem saturated_iff_isUnit_smith_coeff [Module.Finite ℤ M] [Module.Free ℤ M]
    (N : Submodule ℤ M) :
    Saturated N ↔ ∀ i, IsUnit ((N.smithNormalForm (finBasis ℤ M)).2.a i) := by
  let s := (N.smithNormalForm (finBasis ℤ M)).2
  change Saturated N ↔ ∀ i, IsUnit (s.a i)
  have hmem (i) : s.a i • s.bM (s.f i) ∈ N := by
    rw [← s.snf]
    exact (s.bN i).property
  constructor
  · intro h i
    have hi := h.mem (smith_coeff_ne_zero s i) (hmem i)
    have he := s.repr_apply_embedding_eq_repr_smul ⟨_, hi⟩ (i := i)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_eq_same] at he
    exact isUnit_iff_dvd_one.mpr ⟨_, he⟩
  · intro hu m hm x hx
    rw [← s.bM.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine N.sum_mem fun j hj => N.smul_mem _ ?_
    by_cases hj' : j ∈ Set.range s.f
    · obtain ⟨i, rfl⟩ := hj'
      exact (N.smul_mem_iff_of_isUnit (hu i)).mp (hmem i)
    · have he := s.repr_eq_zero_of_notMem_range ⟨_, hx⟩ hj'
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at he
      exact (Finsupp.mem_support_iff.mp hj ((mul_eq_zero.mp he).resolve_left hm)).elim

end SHIGURE.IntegerRegulator.Lattice
