import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Exact
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.H1
import Formal.SHIGURE.Part5.Diagnostics.CellMapDual
import Formal.SHIGURE.Part5.Diagnostics.ThreeMap

/-!
# 構成20.8　式 (20.4) のコチェイン写像と H¹ の比較

## Implementation notes

命題16.2 の自由チェイン写像の双対を整数次数の複体の射にする。
同型の存在だけでは有限計算で調べる写像を特定できないので、閉元の代表に戻り、
一次の誘導射と余核の計算が同じ辺関数を送ることを示す。
-/

namespace SHIGURE.Coarsening

open CategoryTheory Diagnostic HomologicalComplex

universe u
noncomputable section

variable {K L : Cells.{u}} (m : CellMap K L) (hm : m.Compatible)

/-- 構成20.8 で使う命題16.2 の有理コチェイン写像。 -/
def comparison : L.cochains ℚ ⟶ K.cochains ℚ :=
  Three.map (m.shortMap ℚ hm)

/-- 式 (20.4) の頂点関数での評価。 -/
theorem comparison_zero (x : L.V → ℚ) :
    (comparison m hm).f 0 x = x ∘ m.v :=
  funext (m.shortMap_τ₁_apply ℚ hm x)

/-- 式 (20.4) の辺関数での評価。 -/
theorem comparison_one (z : L.E → ℚ) :
    (comparison m hm).f 1 z = pullEdge m z :=
  funext (m.shortMap_τ₂_apply ℚ hm z)

variable [IsEmpty K.F] [IsEmpty L.F]

/-- 構成20.8 の余核の比較は、定義16.1 の複体に式 (20.4) が誘導する写像と一致する。 -/
theorem comparison_h1 :
    h1Equiv K ∘ induced m hm = homologyMap (comparison m hm) 1 ∘ h1Equiv L := by
  funext x
  obtain ⟨z, rfl⟩ := classOf_surjective L x
  rw [Function.comp_apply, Function.comp_apply, induced_classOf, h1Equiv_classOf,
    h1Equiv_classOf, Diagnostic.homologyMap_classOf]
  apply congrArg (Diagnostic.classOf (K.cochains ℚ) 1)
  apply Subtype.ext
  rw [Diagnostic.mapCocycle_val, edgeCocycle_val, edgeCocycle_val, comparison_one]

/-- 構成20.8 で面のない場合の H¹ の比較を余核の全単射性で判定できる。 -/
theorem comparison_isIso_iff :
    IsIso (homologyMap (comparison m hm) 1) ↔ Function.Bijective (induced m hm) := by
  rw [ConcreteCategory.isIso_iff_bijective, ← (h1Equiv K).bijective.of_comp_iff' _,
    comparison_h1, (h1Equiv L).bijective.of_comp_iff]

namespace Table

variable (M : Table.{u}) (R : M.Candidate) (A : Set R.1.Class)

/-- 式 (20.4) の比較射。商支持範囲を細かい側へ引き戻した複体を終域とする。 -/
def compareComplex :
    ((M.quotient R).graph A).cochains ℚ ⟶ (M.graph (R.1.proj ⁻¹' A)).cochains ℚ :=
  comparison _ (M.visibleMap_compatible R A)

/-- 式 (20.4) の縮約辺での値は零。 -/
theorem compareComplex_zero (z : ((M.quotient R).graph A).E → ℚ)
    (e : (M.graph (R.1.proj ⁻¹' A)).E)
    (h : R.2.proj e.val.val.1 = R.2.proj e.val.val.2) :
    (M.compareComplex R A).f 1 z e = 0 := by
  rw [compareComplex, comparison_one, pullEdge_apply, (M.visibleMap_none R A e).mpr h]
  rfl

/-- 式 (20.4) で縮約されない辺では、商辺の関数値を読む。 -/
theorem compareComplex_edge (z : ((M.quotient R).graph A).E → ℚ)
    (e : (M.graph (R.1.proj ⁻¹' A)).E) (b : ((M.quotient R).graph A).E)
    (hs : R.2.proj e.val.val.1 = b.val.val.1) (ht : R.2.proj e.val.val.2 = b.val.val.2) :
    (M.compareComplex R A).f 1 z e = z b := by
  rw [compareComplex, comparison_one, pullEdge_apply, (M.visibleMap_some R A e b).mpr ⟨hs, ht⟩]
  rfl

/-- 構成20.8 の安全性は、全支持範囲での式 (20.4) の H¹ 同型と同値。 -/
theorem safe_iff_homologyMap :
    M.Safe R ↔ ∀ B : Set R.1.Class, IsIso (homologyMap (M.compareComplex R B) 1) :=
  forall_congr' fun B => (comparison_isIso_iff _ (M.visibleMap_compatible R B)).symm

end Table
end
end SHIGURE.Coarsening
