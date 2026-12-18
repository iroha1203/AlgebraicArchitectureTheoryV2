import Formal.SHIGURE.Part5.Transport.ModeIntegerTest

/-!
# 定理14.5　輸送前後の整数値の読み取り

## Implementation notes

線形写像を実際の入力で計算し、指定したグラフの誤った出力を排除する。
標準射に対する可換性で、符号反転が外部に表示された値に及ぶことを確かめる。
-/

open CategoryTheory SHIGURE.TensorRealization
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- 整数の純テンソル上での値。 -/
theorem one : raw.quantity () input = (1 : ℤ) := by
  letI : Fintype (TensorPosition [()]) := Fintype.ofFinite _
  have h : (fun i : TensorPosition [()] => input.get i.2) = fun _ => (1 : ℤ) := by
    funext i
    obtain ⟨_,v⟩ := i
    cases v with
    | here => rfl
    | there j => cases j
  change (MultilinearMap.mkPiRing ℤ (TensorPosition [()]) (1 : ℤ))
    (fun i => input.get i.2) = (1 : ℤ)
  rw [h]
  letI : Nonempty (TensorPosition [()]) := ⟨⟨(),.here⟩⟩
  simp [MultilinearMap.mkPiRing_apply]

/-- 値が零のグラフは同じ量と入力の事実にならない。 -/
theorem rejects_zero : ¬ raw.quantity () input = (0 : ℤ) :=
  fun h => Int.one_ne_zero (one.symm.trans h)

/-- 元の観測では 1 が表示される。 -/
theorem original :
    Native.observe (row.evaluation.observe.obj reading) () input = (⟨(),(1 : ℤ)⟩ : Base.Point base) := by
  refine Sigma.ext rfl ?_
  refine (heq_of_eq (overId_apply (StructureMap.id base.data) () (raw.quantity () input))).trans ?_
  exact heq_of_eq one

/-- 量のグラフは同じ線形写像のグラフであり、底で表示される値が −1 に変わる。 -/
theorem reversed :
    let t := row.canonical reading sign
    let g := row.evaluation.observe.map t.standard.hom
    Native.observe (row.evaluation.observe.obj t.target) (g.map.lang.names.onQuantity ())
      (Native.mapInputs g.map input (congrArg Arity.inputs (g.map.lang.names.quantityArity ()))) =
        (⟨(),(-1 : ℤ)⟩ : Base.Point base) := by
  intro t g
  have h := Native.observe_map g () input
  rw [original] at h
  refine h.trans ?_
  have b : g.base = arrow Neg.neg := Category.id_comp (arrow Neg.neg)
  change Base.point g.base (⟨(),(1 : ℤ)⟩ : Base.Point base) = _
  rw [b]
  exact Sigma.ext rfl (heq_of_eq (overId_apply (act Neg.neg) () (1 : ℤ)))

end SHIGURE.Transport.Exact.Integer
