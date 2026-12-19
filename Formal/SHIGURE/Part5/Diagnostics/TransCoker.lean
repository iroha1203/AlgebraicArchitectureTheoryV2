import Formal.SHIGURE.Part5.Diagnostics.TransCompare

/-!
# 定理16.6　一次比較の余核の短完全列

## Implementation notes

構成16.5 の有理係数の比較に定理16.3 の六項完全列を適用する。
中央の項には原始比較の余核を使い、`T_eq` から得る商の同型で合成の余核と同定する。
右端には五項完全列から得た `cokerBEquiv` を用いる。直和への分解には補空間の選択が
必要になるので、両射を代表元の公式とともに短完全列の形で与える。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の余核の同定。構成16.5 の分解により同じ代表元を使える。 -/
private def cokerCompEquiv :
    Defect.Coker ((b m hm).comp (a m hm)) ≃ₗ[ℚ] Defect.Coker (T m hm) :=
  Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (T_eq m hm).symm)

/-- 定理16.6 の余核短完全列の左の射。構成16.5 の評価が剰余類に誘導する。 -/
def cokerPush : Defect.Coker (a m hm) →ₗ[ℚ] Defect.Coker (T m hm) :=
  (cokerCompEquiv m hm).toLinearMap.comp (Defect.push (a m hm) (b m hm))

/-- 定理16.6 の余核短完全列の右の射。命題16.2 の適合条件のもとで得た
五項完全列の同型を定理16.3 の射影に続ける。 -/
def cokerProject : Defect.Coker (T m hm) →ₗ[ℚ] LinearMap.ker (τ m hm) :=
  (cokerBEquiv m hm).toLinearMap.comp
    ((Defect.project (a m hm) (b m hm)).comp (cokerCompEquiv m hm).symm.toLinearMap)

/-- 定理16.6 の `cokerPush` の代表元公式。構成16.5 の順像係数の任意の一次類に適用する。 -/
theorem cokerPush_apply (x : (direct m hm).homology 1) :
    cokerPush m hm ((a m hm).range.mkQ x) = (T m hm).range.mkQ (b m hm x) := rfl

/-- 定理16.6 の `cokerProject` の代表元公式。構成16.5 の細側の任意の一次類を
退化部分に制限して適合空間に移す。 -/
theorem cokerProject_apply (x : (K.cochains ℚ).homology 1) :
    (cokerProject m hm ((T m hm).range.mkQ x)).val = toR m hm x :=
  cokerBEquiv_apply m hm x

/-- 定理16.6 の余核短完全列の左の単射性。構成16.5 の評価の一次単射性から
定理16.3 の相殺写像の像が零になる。 -/
theorem cokerPush_injective : Function.Injective (cokerPush m hm) := by
  refine (cokerCompEquiv m hm).injective.comp
    (show Function.Injective (Defect.push (a m hm) (b m hm)) from ?_)
  rw [← LinearMap.ker_eq_bot, ← Defect.range_cancel_eq_ker_push, LinearMap.range_eq_bot]
  apply LinearMap.ext
  intro x
  have hx : x.val = 0 := (b_injective m hm)
    ((LinearMap.mem_ker.mp x.property).trans (map_zero _).symm)
  rw [Defect.cancel_apply, hx, map_zero, LinearMap.zero_apply]

/-- 定理16.6 の原始比較の余核での完全性。構成16.5 の分解と五項列の同型で
定理16.3 の合成の余核における完全性を移す。 -/
theorem range_cokerPush_eq_ker_cokerProject :
    (cokerPush m hm).range = (cokerProject m hm).ker := by
  have h := LinearMap.exact_iff.mpr (Defect.range_push_eq_ker_project (a m hm) (b m hm)).symm
  have h' := ((cokerCompEquiv m hm).conj_exact_iff_exact _ _).mpr h
  exact h'.linearMap_ker_eq.symm.trans ((cokerBEquiv m hm).ker_comp _).symm

/-- 定理16.6 の余核短完全列の右の全射性。構成16.5 の比較から得た同型の間で
定理16.3 の射影の全射性を使う。 -/
theorem cokerProject_surjective : Function.Surjective (cokerProject m hm) :=
  (cokerBEquiv m hm).surjective.comp
    ((Defect.project_surjective (a m hm) (b m hm)).comp (cokerCompEquiv m hm).symm.surjective)

/-- 定理16.6 の余核の三項。構成16.5 の有理係数で加群の圏の短複体にまとめる。 -/
def cokerSequence : ShortComplex (ModuleCat.{u} ℚ) :=
  ShortComplex.moduleCatMk (X₃ := LinearMap.ker (τ m hm)) (cokerPush m hm) (cokerProject m hm)
    (LinearMap.exact_iff.mpr (range_cokerPush_eq_ker_cokerProject m hm).symm).linearMap_comp_eq_zero

/-- 定理16.6 の余核短完全列の左の射は構成16.5 の評価から誘導した `cokerPush`。 -/
theorem cokerSequence_f : (cokerSequence m hm).f = ModuleCat.ofHom (cokerPush m hm) := rfl

/-- 定理16.6 の余核短完全列の右の射は構成16.5 の比較から得た `cokerProject`。 -/
theorem cokerSequence_g : (cokerSequence m hm).g =
    ModuleCat.ofHom (Y := LinearMap.ker (τ m hm)) (cokerProject m hm) := rfl

/-- 定理16.6 証明第4段の余核短完全列。命題16.2 の適合条件を満たす粗細セル比較に対し、
構成16.5 の有理係数で係数差の余核と連結射の核を原始比較の余核に結びつける。 -/
theorem cokerSequence_shortExact : (cokerSequence m hm).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).mpr (cokerPush_injective m hm)
  exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    (range_cokerPush_eq_ker_cokerProject m hm)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (cokerProject_surjective m hm)

end SHIGURE.Diagnostic.Image
