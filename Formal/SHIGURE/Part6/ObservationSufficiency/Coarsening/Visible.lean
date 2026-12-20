import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Graph
import Formal.SHIGURE.Part5.Diagnostics.CellMapVisible

/-!
# 構成20.8　任意の支持部分集合でのセル比較

## Implementation notes

数学的な比較はすべての集合に対する命題16.2 の可視制限である。
列挙では集合への所属を判定できる場合だけ `Fintype` を使う。部分集合を表す
列挙の違いによって可視セルの型や式 (20.4) が変わることを避けるためである。
-/

namespace SHIGURE.Coarsening.Table

open Diagnostic
universe u

variable (M : Table.{u}) (A : Set M.T)

/-- 構成20.8 の部分グラフ。商表に適用すると Kᴿ_A を与える。 -/
def graph : Cells.{u} := M.supports.visible M.supports_mono A

/-- 可視頂点の等号は元の頂点名で計算する。 -/
instance : DecidableEq (M.graph A).V :=
  inferInstanceAs (DecidableEq {v : M.V // ∃ t, M.support v t ∧ t ∈ A})

/-- 可視辺の等号は順序対の等号で計算する。 -/
instance : DecidableEq (M.graph A).E :=
  inferInstanceAs (DecidableEq {e : M.Edge // ∃ t, t ∈ M.edgeSupport e.val.1 e.val.2 ∧ t ∈ A})

/-- 構成20.8 の有限検査で可視頂点を列挙する。 -/
instance [DecidablePred (· ∈ A)] : Fintype (M.graph A).V :=
  inferInstanceAs (Fintype {v : M.V // ∃ t, M.support v t ∧ t ∈ A})

/-- 構成20.8 の有限検査で同一の値が両端を支持する可視辺を列挙する。 -/
instance [DecidablePred (· ∈ A)] : Fintype (M.graph A).E :=
  inferInstanceAs (Fintype {e : M.Edge // ∃ t,
    (M.support e.val.1 t ∧ M.support e.val.2 t) ∧ t ∈ A})

/-- 構成20.8 の部分グラフにも二次の面は存在しない。 -/
instance : IsEmpty (M.graph A).F := ⟨fun f => PEmpty.elim f.val⟩

/-- `graph` の可視辺を両端の元の頂点名で比較する。 -/
theorem edge_ext {e f : (M.graph A).E}
    (hs : ((M.graph A).s e).val = ((M.graph A).s f).val)
    (ht : ((M.graph A).t e).val = ((M.graph A).t f).val) : e = f :=
  Subtype.ext (Subtype.ext (Prod.ext hs ht))

/-- `graph` の頂点の可視性と構成20.8 の交差条件の一致。 -/
theorem vertex_iff (v : M.V) :
    (∃ a : (M.graph A).V, a.val = v) ↔ ∃ t, M.support v t ∧ t ∈ A :=
  ⟨fun ⟨a, h⟩ => h ▸ a.property, fun h => ⟨⟨v, h⟩, rfl⟩⟩

/-- `graph` の有向辺が可視であるための必要十分条件。 -/
theorem edge_iff (v w : M.V) :
    (∃ e : (M.graph A).E, e.val.val = (v, w)) ↔
      M.edge v w ∧ ∃ t, t ∈ M.edgeSupport v w ∧ t ∈ A := by
  constructor
  · rintro ⟨⟨⟨⟨x,y⟩, he⟩, h⟩, hxy⟩
    cases hxy
    exact ⟨he, h⟩
  · exact fun ⟨he, h⟩ => ⟨⟨⟨(v, w), he⟩, h⟩, rfl⟩

variable (R : M.Candidate) (B : Set R.1.Class)

/-- 構成20.8 の任意の B に対するセル対応。細い側の可視範囲は値の商の逆像を取る。 -/
def visibleMap :
    CellMap (M.graph (R.1.proj ⁻¹' B)) ((M.quotient R).graph B) :=
  (M.projection R).visibleMap M.supports_mono (M.quotient R).supports_mono
    (M.projection_maps R) (Set.mapsTo_preimage R.1.proj B)

/-- 式 (20.4) を作る命題16.2 の可視制限の整合条件。 -/
theorem visibleMap_compatible : (M.visibleMap R B).Compatible :=
  (M.projection_compatible R).visibleMap M.supports_mono (M.quotient R).supports_mono
    (M.projection_maps R) (Set.mapsTo_preimage R.1.proj B)

/-- 可視部分系への制限後も頂点の像は同じ剰余類。 -/
theorem visibleMap_v (x : (M.graph (R.1.proj ⁻¹' B)).V) :
    ((M.visibleMap R B).v x).val = R.2.proj x.val := rfl

/-- 式 (20.4) の一次成分で零を返す辺を判定する。 -/
theorem visibleMap_none (e : (M.graph (R.1.proj ⁻¹' B)).E) :
    (M.visibleMap R B).e e = none ↔ R.2.proj e.val.val.1 = R.2.proj e.val.val.2 :=
  ((M.projection R).visibleMap_e_eq_none_iff M.supports_mono (M.quotient R).supports_mono
    (M.projection_maps R) (Set.mapsTo_preimage R.1.proj B) e).trans
      (M.projection_none R e.val)

/-- 非縮約辺は商頂点の順序対で一意に指定される。 -/
theorem visibleMap_some (e : (M.graph (R.1.proj ⁻¹' B)).E) (b : ((M.quotient R).graph B).E) :
    (M.visibleMap R B).e e = some b ↔
      R.2.proj e.val.val.1 = b.val.val.1 ∧ R.2.proj e.val.val.2 = b.val.val.2 := by
  constructor
  · intro h
    obtain ⟨hs, ht⟩ := (M.visibleMap_compatible R B).edge _ _ h
    exact ⟨congrArg Subtype.val hs, congrArg Subtype.val ht⟩
  · rintro ⟨hs, ht⟩
    cases h : (M.visibleMap R B).e e with
    | none =>
      exact (b.val.property.1 (hs.symm.trans (((M.visibleMap_none R B e).mp h).trans ht))).elim
    | some d =>
      obtain ⟨hs', ht'⟩ := (M.visibleMap_compatible R B).edge _ _ h
      exact congrArg some ((M.quotient R).edge_ext B
        ((congrArg Subtype.val hs').symm.trans hs) ((congrArg Subtype.val ht').symm.trans ht))

end SHIGURE.Coarsening.Table
