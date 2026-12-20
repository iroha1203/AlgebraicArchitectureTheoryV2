import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Matrix

/-!
# 構成20.8　比較行列とその核・余核の有限判定

## Implementation notes

商側の各基底の辺関数を引き戻して細い側の座標を取る。これにより、抽象的な
商加群の元を計算に使わずに比較行列を得る。番号順は任意で、最終的な判定は
どの番号付けでも同じ命題を決定するため、`Trunc.recOnSubsingleton` により
有限集合に人為的な全順序を付けずに計算を実行できる。
-/

namespace SHIGURE.Coarsening.Numbering

open Diagnostic Matrix Smith

universe u
variable {K L : Cells.{u}} (b : Numbering K) (c : Numbering L) (m : CellMap K L)

/-- 構成20.8 の有理比較行列。商側の基底の代表を式 (20.4) で引き戻して消去する。 -/
def comparison : Mat ℚ b.dimension c.dimension :=
  Matrix.of fun i j => b.coordinates (pullEdge m (c.representative (Pi.single j 1))) i

/-- `comparison` は誘導写像を計算された二つの基底で表示する行列。 -/
theorem comparison_eq (hm : m.Compatible) :
    b.comparison c m = LinearMap.toMatrix'
      (b.basisEquiv.toLinearMap.comp
        ((induced m hm).comp c.basisEquiv.symm.toLinearMap)) := by
  ext i j
  rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, c.basisEquiv_symm, induced_classOf,
    b.basisEquiv_classOf]
  rfl

/-- `comparison` の作用は任意の座標で余核上の誘導写像と一致する。 -/
theorem comparison_mulVec (hm : m.Compatible) :
    (b.comparison c m).mulVec = b.basisEquiv ∘ (induced m hm ∘ c.basisEquiv.symm) := by
  funext z
  rw [b.comparison_eq c m hm, LinearMap.toMatrix'_mulVec]
  rfl

/-- 構成20.8 の比較行列の全単射性は式 (20.4) の誘導写像の全単射性と同値。 -/
theorem comparison_iff (hm : m.Compatible) :
    Function.Bijective (b.comparison c m).mulVec ↔ Function.Bijective (induced m hm) := by
  rw [b.comparison_mulVec c m hm, b.basisEquiv.bijective.of_comp_iff',
    c.basisEquiv.symm.bijective.of_comp_iff]

/-- 任意の番号付けの下で、二回の端点差消去と比較行列の消去により誘導写像を判定する。 -/
def decideInduced (hm : m.Compatible) : Decidable (Function.Bijective (induced m hm)) :=
  letI := Elimination.decideBijective (b.comparison c m)
  decidable_of_iff _ (b.comparison_iff c m hm)

/-- 可視な二つの有限集合から一時的な行・列番号を得る。判定だけに用いて番号順を忘れる。 -/
def enumerate (K : Cells.{u}) [Fintype K.V] [Fintype K.E] [DecidableEq K.V] [DecidableEq K.E] :
    Trunc (Numbering K) := do
  let v ← Fintype.truncEquivFin K.V
  let e ← Fintype.truncEquivFin K.E
  return ⟨Fintype.card K.V, Fintype.card K.E, v.symm, e.symm⟩

/-- 構成20.8 の可視セル対応の同型判定。空グラフも同じ消去手続きに渡す。 -/
def test [Fintype K.V] [Fintype K.E] [DecidableEq K.V] [DecidableEq K.E]
    [Fintype L.V] [Fintype L.E] [DecidableEq L.V] [DecidableEq L.E] (hm : m.Compatible) :
    Decidable (Function.Bijective (induced m hm)) :=
  Trunc.recOnSubsingleton (enumerate K) fun b =>
    Trunc.recOnSubsingleton (enumerate L) fun c => b.decideInduced c m hm

end SHIGURE.Coarsening.Numbering
