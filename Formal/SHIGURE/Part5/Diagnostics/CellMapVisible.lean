import Formal.SHIGURE.Part5.Diagnostics.CellMap
import Formal.SHIGURE.Part5.Diagnostics.Visible

/-!
# 命題16.2　可視部分セル系へのセル対応の制限

## Implementation notes

定義16.1 の支持の単調性を両側に置き、命題16.2 の条件 3 で可視性のwitnessを移す。
`Set.MapsTo ρ A B` はラベルの逆像に対して `preimage_labelSet_coarsen` から、
支持制限も課す場合には `preimage_labelSet_inter` から得られる。ここでは集合を一般に
取ることで、同じ構成をどちらにも使う。

辺と面には `Option.attachWith` を使い、像を持つ場合だけ可視性の証明を付ける。
witnessをセル名に含めると同じセルの座標が重複する。退化面の整数零和は可視な辺の
包含が誘導する自由加群の単射で反映するため、三辺の重複を個別に分類する必要がない。
-/

universe u v w

namespace SHIGURE.Diagnostic.CellMap

variable {K M : Cells.{u}} {T : Type v} {U : Type w}
    {ρ : T → U} {S : Support K T} {R : Support M U} {A : Set T} {B : Set U}

/-- 命題16.2 の可視性の補題。支持とラベルの両方に同じwitnessの像を使う。 -/
private theorem map_witness {C : Set T} {D : Set U}
    (hCD : Set.MapsTo ρ C D) (hAB : Set.MapsTo ρ A B) :
    (∃ t, t ∈ C ∧ t ∈ A) → ∃ u, u ∈ D ∧ u ∈ B
  | ⟨t, ht, ha⟩ => ⟨ρ t, hCD ht, hAB ha⟩

section Projection

variable (m : CellMap K M) (hS : S.FaceMono) (hR : R.FaceMono)
    (hs : m.MapsSupport ρ S R) (hAB : Set.MapsTo ρ A B)

/-- 命題16.2 の条件 3 とラベルの保存から、定義16.1 の可視部分セル系に対応を誘導する。 -/
def visibleMap : CellMap (S.visible hS A) (R.visible hR B) where
  v x := ⟨m.v x.val, map_witness (hs.vertex x.val) hAB x.property⟩
  e x := (m.e x.val).attachWith (fun y => ∃ t, t ∈ R.e y ∧ t ∈ B)
    (fun y hy => map_witness (hs.edge x.val y hy) hAB x.property)
  f x := (m.f x.val).attachWith (fun y => ∃ t, t ∈ R.f y ∧ t ∈ B)
    (fun y hy => map_witness (hs.face x.val y hy) hAB x.property)

/-- 命題16.2 の `visibleMap` の頂点公式。支持とラベルの保存で得た像の頂点名を読む。 -/
theorem visibleMap_v (x : (S.visible hS A).V) :
    ((m.visibleMap hS hR hs hAB).v x).val = m.v x.val := rfl

/-- 命題16.2 の `visibleMap` の辺公式。支持とラベルの保存で付けた可視性を忘れる。 -/
theorem visibleMap_e (x : (S.visible hS A).E) :
    ((m.visibleMap hS hR hs hAB).e x).map Subtype.val = m.e x.val := by
  simp only [visibleMap, Option.attachWith_map_subtype_val]

/-- 命題16.2 の `visibleMap` の面公式。支持とラベルの保存で付けた可視性を忘れる。 -/
theorem visibleMap_f (x : (S.visible hS A).F) :
    ((m.visibleMap hS hR hs hAB).f x).map Subtype.val = m.f x.val := by
  simp only [visibleMap, Option.attachWith_map_subtype_val]

/-- 命題16.2 の条件 3 による `visibleMap` で、指定された可視な辺への対応を判定する。 -/
theorem visibleMap_e_eq_some_iff (x : (S.visible hS A).E) (y : (R.visible hR B).E) :
    (m.visibleMap hS hR hs hAB).e x = some y ↔ m.e x.val = some y.val := by
  exact Option.attachWith_eq_some_iff (x := y) (fun z hz => map_witness (hs.edge x.val z hz) hAB x.property)

/-- 命題16.2 の条件 3 による `visibleMap` で、辺の退化を元の対応で判定する。 -/
theorem visibleMap_e_eq_none_iff (x : (S.visible hS A).E) :
    (m.visibleMap hS hR hs hAB).e x = none ↔ m.e x.val = none := by
  exact Option.attachWith_eq_none_iff (fun z hz => map_witness (hs.edge x.val z hz) hAB x.property)

/-- 命題16.2 の条件 3 による `visibleMap` で、指定された可視な面への対応を判定する。 -/
theorem visibleMap_f_eq_some_iff (x : (S.visible hS A).F) (y : (R.visible hR B).F) :
    (m.visibleMap hS hR hs hAB).f x = some y ↔ m.f x.val = some y.val := by
  exact Option.attachWith_eq_some_iff (x := y) (fun z hz => map_witness (hs.face x.val z hz) hAB x.property)

/-- 命題16.2 の条件 3 による `visibleMap` で、面の退化を元の対応で判定する。 -/
theorem visibleMap_f_eq_none_iff (x : (S.visible hS A).F) :
    (m.visibleMap hS hR hs hAB).f x = none ↔ m.f x.val = none := by
  exact Option.attachWith_eq_none_iff (fun z hz => map_witness (hs.face x.val z hz) hAB x.property)

end Projection

/-- 命題16.2 の条件 2 を可視な辺へ戻す補題。可視部分型の包含の単射性を用いる。 -/
private theorem cancel_of_map {X Y : Type*} (g : X → Y) (hg : Function.Injective g)
    (x y z : Option X) (h : atom ℤ (x.map g) - atom ℤ (y.map g) + atom ℤ (z.map g) = 0) :
    atom ℤ x - atom ℤ y + atom ℤ z = 0 := by
  have hinj : Function.Injective (Finsupp.lmapDomain ℤ ℤ g) := Finsupp.mapDomain_injective hg
  have ha (a : Option X) : Finsupp.lmapDomain ℤ ℤ g (atom ℤ a) = atom ℤ (a.map g) := by
    cases a <;> simp only [atom_none, atom_some, Option.map_none, Option.map_some,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_zero, Finsupp.mapDomain_single]
  apply hinj
  rw [map_add, map_sub, ha, ha, ha, map_zero]
  exact h

/-- 命題16.2 の可視部分系での整合性。元の辺・面の整合性を、条件 3 とラベルの保存で
得た `visibleMap` に移す。両側の支持の単調性は定義16.1 による。 -/
theorem Compatible.visibleMap {m : CellMap K M} (hm : m.Compatible)
    (hS : S.FaceMono) (hR : R.FaceMono) (hs : m.MapsSupport ρ S R)
    (hAB : Set.MapsTo ρ A B) : (m.visibleMap hS hR hs hAB).Compatible where
  edge x y h := by
    obtain ⟨hs₀, ht₀⟩ := hm.edge x.val y.val ((m.visibleMap_e_eq_some_iff hS hR hs hAB x y).mp h)
    exact ⟨Subtype.ext hs₀, Subtype.ext ht₀⟩
  collapse x h := by
    exact Subtype.ext (hm.collapse x.val ((m.visibleMap_e_eq_none_iff hS hR hs hAB x).mp h))
  face x y h := by
    simp only [visibleMap_e_eq_some_iff]
    exact hm.face x.val y.val ((m.visibleMap_f_eq_some_iff hS hR hs hAB x y).mp h)
  cancel x h := by
    apply cancel_of_map Subtype.val Subtype.val_injective
    simp only [visibleMap_e]
    exact hm.cancel x.val ((m.visibleMap_f_eq_none_iff hS hR hs hAB x).mp h)

end SHIGURE.Diagnostic.CellMap
