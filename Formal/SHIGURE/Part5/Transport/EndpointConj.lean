import Formal.SHIGURE.Part5.Transport.EndpointKernel

/-!
# 定理15.12　観測核の間の共役と適合部分群

## Implementation notes

本文の共役を `Aut.autMulEquivOfIso` で表し、観測核の像を同定して
`MulEquiv.subgroupMap` で制限する。逆写像を別に定義すると、全自己同型群での
共役の逆写像と一致することを改めて示す必要がある。
適合条件は端点の正方形で定義してあるので、グラフ表示は部分群の等式として得る。
-/

open CategoryTheory
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Endpoint

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
  (O : C ⥤ D) {X Y : C} (c : X ≅ Y)

/-- 定理15.12 の共役と観測の交換式。本文の関手 `O` と同型 `c` から関手性で従う。 -/
theorem mapAut_conj (a : Aut X) :
    O.mapAut Y (Aut.autMulEquivOfIso c a) =
      Aut.autMulEquivOfIso (O.mapIso c) (O.mapAut X a) := by
  apply Aut.ext
  change O.map (c.inv ≫ a.hom ≫ c.hom) = O.map c.inv ≫ O.map a.hom ≫ O.map c.hom
  rw [O.map_comp, O.map_comp]

/-- 定理15.12 の観測核の像。本文の同型の逆に `mapAut_conj` を適用する。 -/
theorem map_invisible :
    (invisible O X).map (Aut.autMulEquivOfIso c).toMonoidHom = invisible O Y := by
  rw [Subgroup.map_equiv_eq_comap_symm']
  apply Subgroup.ext
  intro b
  change O.mapAut X (Aut.autMulEquivOfIso c.symm b) = 1 ↔ O.mapAut Y b = 1
  rw [mapAut_conj, MulEquiv.map_eq_one_iff]

/-- 定理15.12 の群同型 T。本文の観測関手と比較同型から `map_invisible` で構成する。 -/
def transport : invisible O X ≃* invisible O Y :=
  ((Aut.autMulEquivOfIso c).subgroupMap (invisible O X)).trans
    (MulEquiv.subgroupCongr (map_invisible O c))

/-- 定理15.12 の左端の観測核で、`transport` が本文の共役の制限であることを示す。 -/
theorem transport_val (a : invisible O X) :
    (transport O c a).val = Aut.autMulEquivOfIso c a.val := rfl

/-- 定理15.12 の核の元に対する `transport` の射の公式。本文の同型の逆から順に合成する。 -/
theorem transport_hom (a : invisible O X) :
    (transport O c a).val.hom = c.inv ≫ a.val.hom ≫ c.hom := rfl

/-- 定理15.12 の適合部分群 L のグラフ表示。本文の比較同型で可換式を解く。 -/
theorem compatible_eq_graph :
    compatible O c = (transport O c).toMonoidHom.graph := by
  apply Subgroup.ext
  intro g
  rw [mem_compatible, MonoidHom.mem_graph]
  change _ ↔ transport O c g.1 = g.2
  rw [Subtype.ext_iff, Aut.ext_iff, transport_hom, c.inv_comp_eq]

end SHIGURE.Transport.Endpoint
