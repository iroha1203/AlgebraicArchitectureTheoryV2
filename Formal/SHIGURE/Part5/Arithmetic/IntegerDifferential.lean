import Formal.SHIGURE.Part5.Arithmetic.IntegerFrame
import Formal.SHIGURE.Part5.Arithmetic.IntegerLayout
import Formal.SHIGURE.Part4.Ariadne.AdjustmentFace
import Formal.SHIGURE.Part4.Ariadne.ScopeComplex

/-!
# 例16.30　許可された辺補正と面微分

## Implementation notes

第11章の許可範囲を保つため、`design.C1` の任意の元について候補辺の値だけを
整数座標で指定する。面微分を初めから整数行列で与えると経路の輸送が見えなくなるため、
式 (11.3) の二つの経路和を `edgeRho_entry` で計算してから差を取る。
-/

noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine

/-- 例16.30 の左路では `mem_C1_iff` により反転の補正は零で、
候補辺の補正 `m` が最後の反転で符号を変える。 -/
theorem T_left (t : ℤ) (h : design.C1 (choice t) Set.univ) (m : ℤ)
    (hm : h.val (loop .e) = entry t vertex m) (f : cells.F) :
    (choice t).T h.val (cells.left f) = entry t (cells.tgt f) (-m) := by
  have ha := ((mem_C1_iff t h.val).mp h.property).1
  have first : (choice t).T h.val (loop .a).2.2.toPath = h.val (loop .a) :=
    (choice t).T_edge h.val (loop .a).2.2
  change (choice t).edgeRho (loop .a)
    ((choice t).edgeRho (loop .e) ((choice t).T h.val (loop .a).2.2.toPath) +
      h.val (loop .e)) + h.val (loop .a) = _
  rw [first, ha, map_zero, zero_add, add_zero, hm]
  refine (edgeRho_entry t (loop .a) m).trans ?_
  change entry t vertex (-1 * m) = entry t vertex (-m)
  rw [neg_one_mul]

/-- 例16.30 の右路では `mem_C1_iff` により固定平行移動の補正は零で、
その線形成分は候補辺の補正 `m` を保つ。 -/
theorem T_right (t : ℤ) (h : design.C1 (choice t) Set.univ) (m : ℤ)
    (hm : h.val (loop .e) = entry t vertex m) (f : cells.F) :
    (choice t).T h.val (cells.right f) = entry t (cells.tgt f) m := by
  have hr := ((mem_C1_iff t h.val).mp h.property).2
  have first : (choice t).T h.val (loop .e).2.2.toPath = h.val (loop .e) :=
    (choice t).T_edge h.val (loop .e).2.2
  change (choice t).edgeRho (loop .r) ((choice t).T h.val (loop .e).2.2.toPath) +
    h.val (loop .r) = _
  rw [first, hr, add_zero, hm]
  refine (edgeRho_entry t (loop .r) m).trans ?_
  change entry t vertex (1 * m) = entry t vertex m
  rw [one_mul]

/-- 例16.30 の面微分。任意の許可補正の候補辺での値 `m` に対し、
式 (11.3) の経路和の差が整数座標で `-2 * m` を与える。 -/
theorem d1_entry (t : ℤ) (h : design.C1 (choice t) Set.univ) (m : ℤ)
    (hm : h.val (loop .e) = entry t vertex m) (f : cells.F) :
    (design.d1 (choice t) Set.univ h).val f = entry t (cells.tgt f) (-2 * m) := by
  rw [Layout.d1_val, Selection.d1_face, T_left t h m hm, T_right t h m hm, ← map_sub]
  rw [neg_mul, two_mul, neg_add, sub_eq_add_neg]

end SHIGURE.Ariadne.IntegerAffine
