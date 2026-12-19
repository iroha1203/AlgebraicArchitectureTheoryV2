import Formal.SHIGURE.Part5.Diagnostics.LocalCharacter

/-!
# 定理16.6　局所ホモロジーの比較に関する自然性

## Implementation notes

垂直類を退化部分に送る射と可換な二つのホモロジーの比較を扱う。κ の像の保存は核計算から従う。任意の細分でこの正方形があるとは仮定しない。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

variable {K' M' : Cells.{u}} (n : CellMap K' M') (hn : n.Compatible)
  (a : W m hm →ₗ[ℚ] W n hn) (d : (L m hm).homology 1 →ₗ[ℚ] (L n hn).homology 1)
  (h : ∀ w, fromW n hn (a w) = d (fromW m hm w))

include h in
/-- 定理16.6 の余核への射と可換な比較は κ の像を保つ。 -/
theorem map_κ_range (w : W m hm) (hw : w ∈ LinearMap.range (κ m hm)) :
    a w ∈ LinearMap.range (κ n hn) := by
  rw [← ker_fromW, LinearMap.mem_ker] at hw ⊢
  rw [h, hw, map_zero]

/-- 定理16.6 の引き戻しは κ の像を零化する汎関数を保つ。 -/
def pullAnnihilator : R n hn →ₗ[ℚ] (LinearMap.range (κ m hm)).dualAnnihilator :=
  (a.dualMap.comp ((pairingW n hn).toLinearMap.comp (R n hn).subtype)).codRestrict _
    fun r => (Submodule.mem_dualAnnihilator _).mpr fun w hw =>
      (Submodule.mem_dualAnnihilator _).mp (compatPair n hn r).property (a w)
        (map_κ_range m hm n hn a d h w hw)

/-- 定理16.6 の像を消す汎関数の引き戻しは局所ホモロジーで評価できる。 -/
theorem pullAnnihilator_apply (r : R n hn) (w : W m hm) :
    (pullAnnihilator m hm n hn a d h r).val w = pairingW n hn r.val (a w) := rfl

/-- 定理16.6 の局所ホモロジーの比較に沿う適合空間の引き戻し。 -/
def pullR : R n hn →ₗ[ℚ] R m hm :=
  (compatPair m hm).symm.toLinearMap.comp (pullAnnihilator m hm n hn a d h)

/-- 定理16.6 の適合空間の引き戻しは局所ホモロジーの比較と随伴。 -/
theorem pullR_apply (r : R n hn) (w : W m hm) :
    pairingW m hm (pullR m hm n hn a d h r).val w = pairingW n hn r.val (a w) := by
  rw [← compatPair_apply]
  exact congrArg (fun z => z.val w) ((compatPair m hm).apply_symm_apply
    (pullAnnihilator m hm n hn a d h r))

/-- 定理16.6 の退化部分のホモロジーの比較から得る双対の引き戻し。 -/
def pullQ : (Q n hn).homology 1 →ₗ[ℚ] (Q m hm).homology 1 :=
  (dualL m hm).symm.toLinearMap.comp (d.dualMap.comp (dualL n hn).toLinearMap)

/-- 定理16.6 の双対の引き戻しは退化部分のホモロジーの比較と随伴。 -/
theorem pullQ_apply (x : (Q n hn).homology 1) (v : (L m hm).homology 1) :
    dualL m hm (pullQ m hm n hn d x) v = dualL n hn x (d v) :=
  LinearMap.congr_fun ((dualL m hm).apply_symm_apply (d.dualMap (dualL n hn x))) v

/-- 定理16.6 の自然性。垂直類の包含と可換な比較の双対に対して正方形が可換になる。 -/
theorem relationEquiv_natural (x : (Q n hn).homology 1) :
    relationEquiv m hm (pullQ m hm n hn d x) = pullR m hm n hn a d h (relationEquiv n hn x) := by
  apply Subtype.ext
  apply (pairingW m hm).injective
  apply LinearMap.ext
  intro w
  rw [pullR_apply, relationEquiv_apply, relationEquiv_apply, pullQ_apply, h]

end SHIGURE.Diagnostic.Image
