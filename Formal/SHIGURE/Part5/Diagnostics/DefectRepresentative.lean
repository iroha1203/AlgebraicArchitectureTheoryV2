import Formal.SHIGURE.Part5.Diagnostics.DefectSix
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 第16章 §16.2　相殺写像の代表元による判定

## Implementation notes

定理16.3 直後の二つの計算には、定義16.1 の `classOf` と命題16.2 の
`homologyMap_classOf` を使う。閉元の代表を選ぶ関数を固定せず、微分の原像を
存在量化することで、どの代表にも同じ判定が使える。整数次数 `n` と可換環で
二つの計算を行い、六項列の `cancel` への適用では本文の体係数を用いる。
有理係数で `n = 1` とすれば、原像は本文の 0-コチェインになる。
-/

open CategoryTheory HomologicalComplex

universe u v
namespace SHIGURE.Diagnostic.Defect

section

variable {Λ : Type v} [CommRing Λ] {D E : CochainComplex (ModuleCat.{u} Λ) ℤ}

/-- 定理16.3 直後の後段の核の計算。比較 `G` と中間の閉元 `z` を本文から取り、
誘導射がその類を消す条件を細側のコチェインの存在で表す。 -/
theorem classOf_mem_ker_iff (G : D ⟶ E) (n : ℤ)
    (z : LinearMap.ker (D.d n (n+1)).hom) :
    classOf D n z ∈ (homologyMap G n).hom.ker ↔
      ∃ c : E.X (n-1), G.f n z.val = E.d (n-1) n c := by
  rw [LinearMap.mem_ker]
  change homologyMap G n (classOf D n z) = 0 ↔ _
  rw [homologyMap_classOf, classOf_eq_zero_iff, mapCocycle_val, LinearMap.mem_range]
  exact exists_congr fun _ => eq_comm

/-- 定理16.3 直後の前段の像の計算に使う API。本文の比較と二つの閉元に対し、
像の類との一致を中間の微分の式に戻す。 -/
theorem homologyMap_classOf_eq_iff (F : D ⟶ E) (n : ℤ)
    (x : LinearMap.ker (D.d n (n+1)).hom) (z : LinearMap.ker (E.d n (n+1)).hom) :
    homologyMap F n (classOf D n x) = classOf E n z ↔
      ∃ b : E.X (n-1), z.val - F.f n x.val = E.d (n-1) n b := by
  rw [homologyMap_classOf, eq_comm, ← sub_eq_zero, ← map_sub, classOf_eq_zero_iff,
    Submodule.coe_sub, mapCocycle_val, LinearMap.mem_range]
  exact exists_congr fun _ => eq_comm

/-- 定理16.3 直後の前段の像の計算。本文の比較 `F` と中間の閉元 `z` に対し、
粗側の閉元の存在は `classOf_surjective` から得る。 -/
theorem classOf_mem_range_iff (F : D ⟶ E) (n : ℤ)
    (z : LinearMap.ker (E.d n (n+1)).hom) :
    classOf E n z ∈ (homologyMap F n).hom.range ↔
      ∃ (x : LinearMap.ker (D.d n (n+1)).hom) (b : E.X (n-1)),
        z.val - F.f n x.val = E.d (n-1) n b := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨x, rfl⟩ := classOf_surjective D n a
    exact ⟨x, (homologyMap_classOf_eq_iff F n x z).mp ha⟩
  · rintro ⟨x, hx⟩
    exact ⟨classOf D n x, (homologyMap_classOf_eq_iff F n x z).mpr hx⟩

end

/-- 定理16.3 直後の相殺の零判定。本文の二比較と中間の閉元について、
後段の原像条件から相殺写像の入力を作り、前段の代表元の式で零性を判定する。 -/
theorem cancel_classOf_eq_zero_iff {K : Type v} [Field K]
    {D E P : CochainComplex (ModuleCat.{u} K) ℤ} (F : D ⟶ E) (G : E ⟶ P) (n : ℤ)
    (z : LinearMap.ker (E.d n (n+1)).hom)
    (hz : ∃ c : P.X (n-1), G.f n z.val = P.d (n-1) n c) :
    cancel (homologyMap F n).hom (homologyMap G n).hom
        ⟨classOf E n z, (classOf_mem_ker_iff G n z).mpr hz⟩ = 0 ↔
      ∃ (x : LinearMap.ker (D.d n (n+1)).hom) (b : E.X (n-1)),
        z.val - F.f n x.val = E.d (n-1) n b := by
  rw [cancel_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact classOf_mem_range_iff F n z

end SHIGURE.Diagnostic.Defect
