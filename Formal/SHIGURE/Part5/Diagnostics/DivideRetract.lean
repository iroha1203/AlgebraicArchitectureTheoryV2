import Formal.SHIGURE.Part5.Diagnostics.DeformSupport
import Formal.SHIGURE.Part5.Diagnostics.DivideSupport

/-!
# 定理16.22　辺分割と再三角形化の収縮

§16.8 のセル系 `K`、分割する辺 `e`、任意の可換係数環 `Λ` について、
式(16.22a) の `r` とその基底公式を与える。

## Implementation notes

新辺 `c` と追加面 `t_o` の像は零なので、セル名だけの写像では収縮を表せない。
そこで自由加群に値を取る基底表を `liftChain` で線形に延長する。保持辺と出現辺は
`original` で一様に扱い、中心面の各位置で元の辺が復元されることを使う。
この計算は同じ面の中で辺が重複する場合も、出現がない場合も共通である。
-/

open Finsupp (single single_apply_ne_zero)
universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation.Division

variable {K : Cells.{u}} (e : K.E) (Λ : Type w) [CommRing Λ]

/-- 定理16.22 の辺分割の収縮。§16.8 の任意の辺について、
中心面の三辺は元の三辺に戻り、追加面の微分は `0 - e + e` に移る。 -/
def r : Chain (cells (K := K) e) K Λ :=
  liftChain
    (fun | none => single (K.s e) 1 | some x => single x 1)
    (fun
      | none => 0
      | some none => single e 1
      | some (some a) => single (original (K := K) e a) 1)
    (fun | .inl g => single g 1 | .inr _ => 0)
    (fun
      | none => by
        change K.boundary1 Λ 0 = single (K.s e) 1 - single (K.s e) 1
        rw [map_zero, sub_self]
      | some none => K.boundary1_single Λ e
      | some (some a) => K.boundary1_single Λ (original (K := K) e a))
    (fun
      | .inl g => by
        change K.boundary2 Λ (single g 1) =
          single (original (K := K) e (link e g 0)) 1 -
            single (original (K := K) e (link e g 1)) 1 +
            single (original (K := K) e (link e g 2)) 1
        rw [original_link, original_link, original_link]
        exact K.boundary2_single Λ g
      | .inr _ => by
        change K.boundary2 Λ 0 = 0 - single e 1 + single e 1
        rw [map_zero, sub_add_cancel])

/-- 定理16.22 の `r` の頂点公式。§16.8 の新頂点を指定辺の始点に戻す。 -/
theorem r_v (x : Option K.V) :
    (r (K := K) e Λ).v (single x 1) = match x with
      | none => single (K.s e) 1
      | some y => single y 1 := by
  rw [r, (liftChain_apply _ _ _ _ _).1]
  cases x <;> rfl

/-- 定理16.22 の `r` の辺公式。§16.8 の `b` とすべての `d_o` は同じ辺に戻る。 -/
theorem r_e (x : Option (Option (Link (K := K) e))) :
    (r (K := K) e Λ).e (single x 1) = match x with
      | none => 0
      | some none => single e 1
      | some (some a) => single (original (K := K) e a) 1 := by
  rw [r, (liftChain_apply _ _ _ _ _).2.1]
  rcases x with _ | (_ | a) <;> rfl

/-- 定理16.22 の `r` の面公式。§16.8 の中心面だけが元の面に戻る。 -/
theorem r_f (x : K.F ⊕ Occ (K := K) e) :
    (r (K := K) e Λ).f (single x 1) = match x with
      | .inl g => single g 1
      | .inr _ => 0 := by
  rw [r, (liftChain_apply _ _ _ _ _).2.2]
  cases x <;> rfl

/-- 定理16.22 の `r` を支持部分集合に制限するための補題。§16.8 の支持等式だけで
各非零係数の支持包含が従うので、任意の支持 `U` について成り立つ。 -/
theorem r_supported {T : Type v} (U : Support K T) :
    (r (K := K) e Λ).Supported (support e U) U where
  v := by
    intro x y h
    rw [r_v] at h
    cases x <;> rw [(single_apply_ne_zero.mp h).1] <;> exact Set.Subset.rfl
  e := by
    intro x y h
    rw [r_e] at h
    rcases x with _ | (_ | a)
    · exact (h rfl).elim
    · rw [(single_apply_ne_zero.mp h).1]
      exact Set.Subset.rfl
    · rw [(single_apply_ne_zero.mp h).1]
      exact Set.Subset.rfl
  f := by
    intro x y h
    rw [r_f] at h
    cases x
    · rw [(single_apply_ne_zero.mp h).1]
      exact Set.Subset.rfl
    · exact (h rfl).elim

end SHIGURE.Diagnostic.Deformation.Division
