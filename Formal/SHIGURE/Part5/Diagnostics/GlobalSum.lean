import Formal.SHIGURE.Part5.Diagnostics.GlobalLocal
import Formal.SHIGURE.Part5.Diagnostics.FamilySum

/-!
# 定理16.25　比較と制限の有限直和表示

## Implementation notes

定義16.1 の有限ラベルに対し、定理16.24 の比較と制限はともに `Area.map` で扱える。
各次数で `Family.sumEquiv` を使うと、微分の直和表示と同じ座標で
定理16.25 の Law 値成分ごとの写像をまとめられる。ラベルごとに可視セル系が
異なるので、共通のセル系を選ぶ代わりに依存直和の各座標を照合する。
命題16.2 のセル対応と支持・値集合の保存を用い、係数には定義16.1 の可換環で足りる。
-/

universe u v w i r

namespace SHIGURE.Diagnostic.Gluing.Area

variable {K M : Cells.{u}} {T : Type v} {U : Type w} {I : Type i} [Finite I]
    (P : Area K T I) (Q : Area M U I) (k : Type r) [CommRing k]
    (m : CellMap K M) (ρ : T → U) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l))

/-- 定理16.25 の `Area.map` の零次。定義16.1 の有限ラベルで命題16.2 の頂点写像をまとめる。 -/
theorem map_f_zero_comp_sumEquiv0 :
    ((P.map Q k m ρ hm hs hv).f 0).hom.comp (Family.sumEquiv0 Q.cells k).toLinearMap =
      (Family.sumEquiv0 P.cells k).toLinearMap.comp
        (DirectSum.lmap fun l => (P.component Q k m ρ hm hs hv l).τ₁.hom) := by
  apply LinearMap.ext
  intro z
  funext l
  exact (DirectSum.lmap_apply (fun j => (P.component Q k m ρ hm hs hv j).τ₁.hom) z l).symm

/-- 定理16.25 の `Area.map` の一次。定義16.1 の有限ラベルで命題16.2 の辺写像をまとめる。 -/
theorem map_f_one_comp_sumEquiv1 :
    ((P.map Q k m ρ hm hs hv).f 1).hom.comp (Family.sumEquiv1 Q.cells k).toLinearMap =
      (Family.sumEquiv1 P.cells k).toLinearMap.comp
        (DirectSum.lmap fun l => (P.component Q k m ρ hm hs hv l).τ₂.hom) := by
  apply LinearMap.ext
  intro z
  funext l
  exact (DirectSum.lmap_apply (fun j => (P.component Q k m ρ hm hs hv j).τ₂.hom) z l).symm

/-- 定理16.25 の `Area.map` の二次。定義16.1 の有限ラベルで命題16.2 の面写像をまとめる。 -/
theorem map_f_two_comp_sumEquiv2 :
    ((P.map Q k m ρ hm hs hv).f 2).hom.comp (Family.sumEquiv2 Q.cells k).toLinearMap =
      (Family.sumEquiv2 P.cells k).toLinearMap.comp
        (DirectSum.lmap fun l => (P.component Q k m ρ hm hs hv l).τ₃.hom) := by
  apply LinearMap.ext
  intro z
  funext l
  exact (DirectSum.lmap_apply (fun j => (P.component Q k m ρ hm hs hv j).τ₃.hom) z l).symm

end SHIGURE.Diagnostic.Gluing.Area
