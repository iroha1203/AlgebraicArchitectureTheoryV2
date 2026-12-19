import Formal.SHIGURE.Part5.Diagnostics.DeformChain
import Formal.SHIGURE.Part5.Diagnostics.AddCells

/-!
# 定理16.22　三角形追加の鎖写像

§16.8 のセル系 `K` と追加先の辺 `e`、任意の可換係数環 `Λ` を使う。
以下の基底公式は式(16.22a)の検証と支持への制限に共用する。

## Implementation notes

収縮で新辺 `c` と新面 `f` の像は零になるため、各次数でセル名をセル名へ送る
関数だけでは像を指定できない。定義16.1 の自由加群に値を取る基底表を
`Finsupp.linearCombination` で延長する。端点や三辺の相異は使わない。
-/

open Finsupp (single)
universe u w

noncomputable section
namespace SHIGURE.Diagnostic.Deformation.Addition

variable {K : Cells.{u}} (e : K.E) (Λ : Type w) [CommRing Λ]

/-- 定理16.22 の三角形追加の収縮。任意の辺 `e` で新面の微分を `0 - e + e` に送る。 -/
def r : Chain (cells (K := K) e) K Λ :=
  liftChain
    (fun | none => single (K.s e) 1 | some x => single x 1)
    (fun | none => 0 | some none => single e 1 | some (some a) => single a 1)
    (fun | none => 0 | some g => single g 1)
    (fun
      | none => by
        change K.boundary1 Λ 0 = single (K.s e) 1 - single (K.s e) 1
        rw [map_zero, sub_self]
      | some none => K.boundary1_single Λ e
      | some (some a) => K.boundary1_single Λ a)
    (fun
      | none => by
        change K.boundary2 Λ 0 = 0 - single e 1 + single e 1
        rw [map_zero, sub_add_cancel]
      | some g => K.boundary2_single Λ g)

/-- 定理16.22 の `r` の頂点公式。新頂点は指定辺の始点に戻る。 -/
theorem r_v (x : Option K.V) :
    (r (K := K) e Λ).v (single x 1) = match x with
      | none => single (K.s e) 1
      | some y => single y 1 := by
  cases x <;> rw [r, (liftChain_apply _ _ _ _ _).1]

/-- 定理16.22 の `r` の辺公式。指定辺がループでも二つの新辺を区別する。 -/
theorem r_e (x : Option (Option K.E)) :
    (r (K := K) e Λ).e (single x 1) = match x with
      | none => 0
      | some none => single e 1
      | some (some a) => single a 1 := by
  rcases x with _ | (_ | a) <;> rw [r, (liftChain_apply _ _ _ _ _).2.1]

/-- 定理16.22 の `r` の面公式。指定辺に接する旧面も保持する。 -/
theorem r_f (x : Option K.F) :
    (r (K := K) e Λ).f (single x 1) = match x with
      | none => 0
      | some g => single g 1 := by
  cases x <;> rw [r, (liftChain_apply _ _ _ _ _).2.2]

/-- 定理16.22 の三角形追加の包含。任意の辺 `e` への追加で旧セルの接続を保つ。 -/
def s : Chain K (cells (K := K) e) Λ :=
  liftChain (fun x => single (some x) 1) (fun a => single (some (some a)) 1)
    (fun g => single (some g) 1)
    (fun a => (cells (K := K) e).boundary1_single Λ (some (some a)))
    (fun g => (cells (K := K) e).boundary2_single Λ (some g))

/-- 定理16.22 の `s` の頂点公式。指定辺の始点も旧頂点として含める。 -/
theorem s_v (x : K.V) :
    (s (K := K) e Λ).v (single x 1) = single (some x) 1 := by
  rw [s, (liftChain_apply _ _ _ _ _).1]

/-- 定理16.22 の `s` の辺公式。追加先の辺も保持する。 -/
theorem s_e (a : K.E) :
    (s (K := K) e Λ).e (single a 1) = single (some (some a)) 1 := by
  rw [s, (liftChain_apply _ _ _ _ _).2.1]

/-- 定理16.22 の `s` の面公式。旧面の三辺には重複を許す。 -/
theorem s_f (g : K.F) :
    (s (K := K) e Λ).f (single g 1) = single (some g) 1 := by
  rw [s, (liftChain_apply _ _ _ _ _).2.2]

end SHIGURE.Diagnostic.Deformation.Addition
