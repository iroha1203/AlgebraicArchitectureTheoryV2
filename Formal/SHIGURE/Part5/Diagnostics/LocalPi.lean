import Formal.SHIGURE.Part5.Diagnostics.LocalVertical

/-!
# 定理16.6　垂直部分の一次ホモロジーの分解

## Implementation notes

定義16.1 の粗頂点の有限性により、定理16.6 の直和を積で計算する。
次元だけで同型を選ぶと混在面の像を各成分で追えないため、構成16.5 の
ファイバーへの射影に第一同型定理を適用する。代表の選択は全射性と核の
等式の証明に限り、順方向の写像は同じ垂直サイクルを各粗頂点に制限する。
-/

universe u

noncomputable section
namespace SHIGURE.Diagnostic.Image

variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の垂直サイクルは構成16.5 の各ファイバーで閉じる。
命題16.2 の整合性による `splitVertex_A` を使う。 -/
theorem splitEv_mem_ker (v : LinearMap.ker (A m)) (c : M.V) :
    splitEv m v.val c ∈ LinearMap.ker ((phi m hm c).boundary1 ℚ) := by
  refine (splitVertex_A m hm v.val c).symm.trans ?_
  rw [LinearMap.mem_ker.mp v.property, map_zero]
  rfl

/-- 定理16.6 の `equivPi` を作るため、命題16.2 の整合性のもとで
垂直サイクルを各ファイバーの一次ホモロジーに送る。 -/
private def fiberClasses : LinearMap.ker (A m) →ₗ[ℚ] (∀ c, HΦ m hm c) :=
  LinearMap.pi fun c =>
    (equivΦ m hm c).symm.toLinearMap.comp <|
      (cls _ _ ((phi m hm c).boundary1_comp_boundary2 ℚ)).comp <|
        (((LinearMap.proj c).comp (splitEv m).toLinearMap).comp
          (LinearMap.ker (A m)).subtype).codRestrict _ fun v => splitEv_mem_ker m hm v c

/-- 定理16.6 の `fiberClasses` の評価。構成16.5 の各ファイバーの商表示を使う。 -/
private theorem fiberClasses_apply (v : LinearMap.ker (A m)) (c : M.V) :
    equivΦ m hm c (fiberClasses m hm v c) =
      cls _ _ ((phi m hm c).boundary1_comp_boundary2 ℚ)
        ⟨splitEv m v.val c, splitEv_mem_ker m hm v c⟩ :=
  (equivΦ m hm c).apply_symm_apply _

/-- 定理16.6 の `fiberClasses` の全射性。構成16.5 の各ファイバーで取った
代表を `splitEv` でまとめ、命題16.2 による `splitVertex_A` で閉性を戻す。 -/
private theorem fiberClasses_surjective : Function.Surjective (fiberClasses m hm) := by
  intro z
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice fun c =>
    cls_surjective _ _ _ (equivΦ m hm c (z c))
  obtain ⟨x, hx⟩ := (splitEv m).surjective (fun c => (v c).val)
  have h : x ∈ LinearMap.ker (A m) := by
    apply (splitVertex m).injective
    funext c
    rw [splitVertex_A m hm, hx, map_zero]
    exact (v c).property
  refine ⟨⟨x, h⟩, ?_⟩
  funext c
  apply (equivΦ m hm c).injective
  rw [fiberClasses_apply, ← hv c]
  apply congrArg
  apply Subtype.ext
  exact congrFun hx c

/-- 定理16.6 の `fiberClasses` の核。命題16.2 による `splitEv_V` で面微分を
比較し、各成分の原像を構成16.5 の面の分割に沿って一つにまとめる。 -/
private theorem range_toClosed_eq_ker_fiberClasses :
    LinearMap.range (toClosed (V m) (A m) (vertical_zero m hm)) =
      LinearMap.ker (fiberClasses m hm) := by
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    funext c
    apply (equivΦ m hm c).injective
    rw [Pi.zero_apply, map_zero, fiberClasses_apply, cls_zero]
    exact ⟨splitFv m x c, (splitEv_V m hm x c).symm⟩
  · intro h
    have localPreimage (c : M.V) :
        ∃ y, (phi m hm c).boundary2 ℚ y = splitEv m v.val c := by
      have e := fiberClasses_apply m hm v c
      rw [h, Pi.zero_apply, map_zero] at e
      exact (cls_zero _ _ _ _).mp e.symm
    obtain ⟨y, hy⟩ := Classical.axiomOfChoice localPreimage
    obtain ⟨x, hx⟩ := (splitFv m).surjective y
    refine ⟨x, Subtype.ext ?_⟩
    apply (splitEv m).injective
    funext c
    change splitEv m (V m x) c = splitEv m v.val c
    rw [splitEv_V m hm, hx, hy]

/-- 定理16.6 証明第2段階の垂直部分の同型。命題16.2 の整合性のもと、
構成16.5 のファイバー別に一次ホモロジーを計算する。 -/
def equivPi : HV m hm ≃ₗ[ℚ] (∀ c, HΦ m hm c) :=
  (Submodule.quotEquivOfEq _ _ (range_toClosed_eq_ker_fiberClasses m hm)).trans
    ((fiberClasses m hm).quotKerEquivOfSurjective (fiberClasses_surjective m hm))

/-- 定理16.6 の `equivPi` の代表元公式。命題16.2 の整合性のもとで
垂直閉元の類を構成16.5 の粗頂点上で評価する。 -/
theorem equivPi_vClass (v : LinearMap.ker (A m)) (c : M.V) :
    equivΦ m hm c (equivPi m hm (vClass m hm v) c) =
      cls _ _ ((phi m hm c).boundary1_comp_boundary2 ℚ)
        ⟨splitEv m v.val c, splitEv_mem_ker m hm v c⟩ :=
  fiberClasses_apply m hm v c

end SHIGURE.Diagnostic.Image
