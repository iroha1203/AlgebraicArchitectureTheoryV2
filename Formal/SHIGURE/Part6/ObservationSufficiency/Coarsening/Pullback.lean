import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Comparison
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Invariant
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Identity

/-!
# 構成20.8　可視セルの基底置換と式 (20.4) の自然性

## Implementation notes

セルの名前替えから両側のコチェイン複体の同型を作る。余核上の可換性だけでは
個々の次数での基底置換を読み取れないので、命題16.2 の合成則を用いて
式 (20.4) 自身の可換性を示す。
-/

namespace SHIGURE.Coarsening

open CategoryTheory Diagnostic
universe u
noncomputable section

variable {K L N : Cells.{u}}

/-- 同じセル対応に命題16.2 を適用すれば同じコチェイン写像を得る。 -/
theorem comparison_eq {m n : CellMap K L} (hm : m.Compatible) (hn : n.Compatible)
    (he : m = n) : comparison m hm = comparison n hn := by
  cases he
  rfl

/-- 構成20.8 の名前替えに使う比較射の合成則。 -/
theorem comparison_comp {m : CellMap K L} {n : CellMap L N} (hm : m.Compatible)
    (hn : n.Compatible) :
    comparison n hn ≫ comparison m hm = comparison (m.thenMap n) (hm.thenMap hn) := by
  unfold comparison
  rw [CellMap.shortMap_thenMap, Three.map_comp]

/-- 互いに逆なセル対応によりコチェイン複体に誘導される左逆。 -/
theorem comparison_inverse {m : CellMap K L} {n : CellMap L K} (hm : m.Compatible)
    (hn : n.Compatible) (he : m.thenMap n = CellMap.identity K) :
    comparison n hn ≫ comparison m hm = 𝟙 (K.cochains ℚ) := by
  rw [comparison_comp, comparison_eq _ (CellMap.compatible_identity K) he, comparison,
    CellMap.shortMap_identity, Three.map_id]
  rfl

namespace Table.Iso

variable {M N : Table.{u}} (a : Iso M N)
  {A : Set M.T} {B : Set N.T} (h : ∀ t, t ∈ A ↔ a.t t ∈ B)

/-- 構成20.8 の原始入力の同型による可視コチェイン複体の同型。 -/
def pullback : (N.graph B).cochains ℚ ≅ (M.graph A).cochains ℚ where
  hom := comparison _ (a.rename_compatible h)
  inv := comparison _ (a.symm.rename_compatible (a.symm_mem h))
  hom_inv_id := comparison_inverse _ _ (a.symm.rename_symm (a.symm_mem h))
  inv_hom_id := comparison_inverse _ _ (a.rename_symm h)

/-- 構成20.8 の零次の基底置換は頂点名の置換。 -/
theorem pullback_zero (x : (N.graph B).V → ℚ) :
    (a.pullback h).hom.f 0 x = x ∘ a.vertex h :=
  comparison_zero _ (a.rename_compatible h) x

/-- 構成20.8 の一次の基底置換は有向辺の置換。 -/
theorem pullback_one (z : (N.graph B).E → ℚ) :
    (a.pullback h).hom.f 1 z = z ∘ a.arrow h := by
  change (comparison _ (a.rename_compatible h)).f 1 z = _
  rw [comparison_one]
  rfl

/-- 構成20.8 の原始条件から、式 (20.4) の両側の基底置換との可換性が従う。 -/
theorem compareComplex_square (R : M.Candidate) {U : Set R.1.Class}
    {W : Set (a.transport R).1.Class} (k : ∀ t, t ∈ U ↔ (a.quotient R).t t ∈ W) :
    ((a.quotient R).pullback k).hom ≫ M.compareComplex R U =
      N.compareComplex (a.transport R) W ≫ (a.pullback (a.preimage_mem R k)).hom := by
  change comparison _ ((a.quotient R).rename_compatible k) ≫
      comparison _ (M.visibleMap_compatible R U) =
    comparison _ (N.visibleMap_compatible (a.transport R) W) ≫
      comparison _ (a.rename_compatible (a.preimage_mem R k))
  rw [comparison_comp, comparison_comp]
  exact comparison_eq _ _ (a.visible_square R k)

end Table.Iso

/-- 構成20.8 の恒等分割では商と元のグラフの標準同定の下で式 (20.4) は恒等射。 -/
theorem Table.compareComplex_bot (M : Table.{u}) (A : Set (⊥ : Partition M.T).Class) :
    (M.discreteIso.pullback (A := (⊥ : Partition M.T).proj ⁻¹' A)
      (B := A) (fun _ => Iff.rfl)).inv ≫ M.compareComplex ⊥ A =
    𝟙 ((M.graph ((⊥ : Partition M.T).proj ⁻¹' A)).cochains ℚ) := by
  let h : ∀ t, t ∈ ((⊥ : Partition M.T).proj ⁻¹' A) ↔ M.discreteIso.t t ∈ A := fun _ => Iff.rfl
  have e : M.compareComplex ⊥ A = (M.discreteIso.pullback h).hom :=
    comparison_eq _ _ (M.visibleMap_bot A)
  rw [e]
  exact (M.discreteIso.pullback h).inv_hom_id

end
end SHIGURE.Coarsening
