import Formal.SHIGURE.Part5.Diagnostics.OrderedCells
import Mathlib.Data.Prod.Lex

/-!
# 構成16.2a　細分の添字を像ごとに並べる

## Implementation notes

`Ordered.cells` の辺と面の型は添字の順序に依存する。各比較で順序を選び直すと
中間のセル系を共有できないので、必要な全順序と弱単調性を一緒に取り出せる形にする。
像だけによる比較では同じ像を持つ添字を区別できないため、有限性から得た番号を
辞書式順序の第二成分に使う。番号を選ぶのは証明の中だけである。
-/

namespace SHIGURE.Diagnostic.Ordered

variable {I J K : Type*}

/-- 構成16.2a の `map` 用補題。本文の粗側の全順序を固定し、細側の有限性と
添字写像から、その写像を弱単調にする全順序を構成する。 -/
theorem exists_fine_order [LinearOrder I] [Finite J] (a : J → I) :
    ∃ (_ : LinearOrder J), Monotone a := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  let key : J → I ×ₗ Fin n := fun j => toLex (a j, e j)
  have inj : Function.Injective key := fun _ _ h =>
    e.injective (congrArg (fun p => (ofLex p).2) h)
  exact ⟨LinearOrder.lift' key inj, fun j k h => Prod.Lex.monotone_fst (key j) (key k) h⟩

/-- 構成16.2a の順序の選択。本文の両被覆の有限性と添字写像だけで
`map` に使う二つの全順序と弱単調性が得られる。 -/
theorem exists_orders [Finite I] [Finite J] (a : J → I) :
    ∃ (_ : LinearOrder I) (_ : LinearOrder J), Monotone a := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  letI := LinearOrder.lift' e e.injective
  exact ⟨inferInstance, exists_fine_order a⟩

/-- 構成16.2a の三段階細分。本文の有限添字と二つの細分写像から、中間の
`cells` を共有する二段の比較と直接比較すべてに使える順序を選ぶ。 -/
theorem exists_three_orders [Finite I] [Finite J] [Finite K] (a : J → I) (b : K → J) :
    ∃ (_ : LinearOrder I) (_ : LinearOrder J) (_ : LinearOrder K),
      Monotone a ∧ Monotone b ∧ Monotone (a ∘ b) := by
  obtain ⟨oI, oJ, ha⟩ := exists_orders a
  obtain ⟨oK, hb⟩ := exists_fine_order b
  exact ⟨oI, oJ, oK, ha, hb, ha.comp hb⟩

/-- 構成16.2a の完全な名前替えで添字も移す場合の `map` 用補題。
本文の全単射が選択済みの順序で弱単調なら、同じ添字写像が順序同型を与える。
順序と弱単調性は `exists_fine_order` で粗側の順序からも得られる。 -/
theorem exists_orderIso_of_bijective [LinearOrder I] [LinearOrder J] {a : J → I}
    (ha : Monotone a) (h : Function.Bijective a) :
    ∃ e : J ≃o I, ⇑e = a :=
  ⟨⟨Equiv.ofBijective a h, (ha.strictMono_of_injective h.1).le_iff_le⟩, rfl⟩

/-- 構成16.2a の完全な名前替えで粗側の順序を保つ選択。
本文の有限添字間の全単射を、`exists_fine_order` の順序で順序同型として実現する。 -/
theorem exists_fine_orderIso [LinearOrder I] [Finite J] {a : J → I}
    (h : Function.Bijective a) :
    ∃ (_ : LinearOrder J) (e : J ≃o I), ⇑e = a := by
  obtain ⟨oJ, ha⟩ := exists_fine_order a
  exact ⟨oJ, exists_orderIso_of_bijective ha h⟩

end SHIGURE.Diagnostic.Ordered
