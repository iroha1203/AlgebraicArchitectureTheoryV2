import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Visible
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Cochain

/-!
# 構成20.8　単純有向グラフへのセル対応の一意性

## Implementation notes

商グラフの無ループ性が縮約の有無を決め、単純性が像となる有向辺を決める。
二つの合成の辺成分を場合分けして計算する代わりに、可視頂点での等式を
命題16.2 の整合条件で全成分に拡張する。
-/

namespace SHIGURE.Coarsening

open Diagnostic
universe u

variable {K : Cells.{u}} {M : Table.{u}} {A : Set M.T}

/-- 命題16.2 の整合する比較が無ループグラフに向かうとき、縮約の逆方向も成立する。 -/
theorem edge_none_of_eq (m : CellMap K (M.graph A)) (hm : m.Compatible) (e : K.E)
    (h : m.v (K.s e) = m.v (K.t e)) : m.e e = none := by
  cases k : m.e e with
  | none => rfl
  | some b =>
    obtain ⟨hs, ht⟩ := hm.edge _ _ k
    have hb : b.val.val.1 = b.val.val.2 := congrArg Subtype.val (hs.symm.trans (h.trans ht))
    have he : M.edge b.val.val.1 b.val.val.2 := b.val.property
    rw [hb] at he
    exact (M.noLoop _ he).elim

/-- 構成20.8 の可視グラフへの整合する対応は頂点成分で決まる。 -/
theorem cellMap_ext {m n : CellMap K (M.graph A)} (hm : m.Compatible) (hn : n.Compatible)
    (hv : ∀ v, m.v v = n.v v) : m = n := by
  apply CellMap.ext
  · exact funext hv
  · funext e
    cases h : m.e e with
    | none =>
      exact (edge_none_of_eq n hn _ (by rw [← hv, ← hv]; exact hm.collapse _ h)).symm
    | some b =>
      obtain ⟨hs, ht⟩ := hm.edge _ _ h
      cases k : n.e e with
      | none =>
        have hz := edge_none_of_eq m hm e (by rw [hv, hv]; exact hn.collapse _ k)
        exact h.symm.trans hz
      | some c =>
        obtain ⟨hs', ht'⟩ := hn.edge _ _ k
        exact congrArg some (M.edge_ext A
          (congrArg Subtype.val (hs.symm.trans ((hv _).trans hs')))
          (congrArg Subtype.val (ht.symm.trans ((hv _).trans ht'))))
  · funext f
    cases m.f f with
    | some b => exact isEmptyElim b
    | none =>
      cases n.f f with
      | some c => exact isEmptyElim c
      | none => rfl

/-- 構成20.8 の比較を可視頂点で照合し、余核上の写像の等式に移す。 -/
theorem induced_ext {m n : CellMap K (M.graph A)} (hm : m.Compatible) (hn : n.Compatible)
    (hv : ∀ v, m.v v = n.v v) : induced m hm = induced n hn := by
  cases cellMap_ext hm hn hv
  rfl

end SHIGURE.Coarsening
