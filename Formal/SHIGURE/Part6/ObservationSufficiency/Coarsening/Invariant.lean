import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Transport
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Cells
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Edge
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.H1

/-!
# 構成20.8　比較の自然性と安全性の不変性

## Implementation notes

商表の可視範囲を指定し、原始側では値の商写像による逆像を使う。可視セルの
名前替えで得る可換正方形を余核に移すことで、誘導写像自身が対応する。
次元の比較に置き換える方法では、安全性の定義で使う比較写像の情報が失われる。
-/

namespace SHIGURE.Coarsening.Table.Iso

open Diagnostic
universe u
variable {M N : Table.{u}} (a : Iso M N) (R : M.Candidate)
  {A : Set R.1.Class} {B : Set (a.transport R).1.Class}
  (h : ∀ t, t ∈ A ↔ (a.quotient R).t t ∈ B)

include h in
/-- 構成20.8 の商値の可視範囲の対応は細い側の逆像の対応を誘導する。 -/
theorem preimage_mem (t : M.T) :
    t ∈ R.1.proj ⁻¹' A ↔ a.t t ∈ (a.transport R).1.proj ⁻¹' B :=
  h (R.1.proj t)

/-- 構成20.8 の式 (20.4) の二つの合成はセル対応の段階で一致する。 -/
theorem visible_square :
    (M.visibleMap R A).thenMap ((a.quotient R).rename h) =
      (a.rename (a.preimage_mem R h)).thenMap (N.visibleMap (a.transport R) B) :=
  cellMap_ext ((M.visibleMap_compatible R A).thenMap ((a.quotient R).rename_compatible h))
    ((a.rename_compatible (a.preimage_mem R h)).thenMap
      (N.visibleMap_compatible (a.transport R) B)) (fun _ => rfl)

/-- 構成20.8 の式 (20.4) と基底置換の可換性を一次コホモロジーに移す。 -/
theorem compareH1_square :
    (M.compareH1 R A).comp
      (induced _ ((a.quotient R).rename_compatible h)) =
    (induced _ (a.rename_compatible (a.preimage_mem R h))).comp
      (N.compareH1 (a.transport R) B) := by
  change (induced _ (M.visibleMap_compatible R A)).comp _ =
    LinearMap.comp _ (induced _ (N.visibleMap_compatible (a.transport R) B))
  rw [← induced_thenMap, ← induced_thenMap]
  exact induced_ext _ _ (fun _ => rfl)

/-- 構成20.8 の同型による安全な候補の輸送。任意の終域の範囲を商同型で引き戻す。 -/
theorem safe_transport (hs : M.Safe R) : N.Safe (a.transport R) := by
  intro B
  let A : Set R.1.Class := (a.quotient R).t ⁻¹' B
  have h : ∀ t, t ∈ A ↔ (a.quotient R).t t ∈ B := fun _ => Iff.rfl
  have hb : Function.Bijective ((M.compareH1 R A).comp
      (induced _ ((a.quotient R).rename_compatible h))) :=
    (hs A).comp ((a.quotient R).rename_bijective h)
  rw [a.compareH1_square R h] at hb
  exact ((a.rename_bijective (a.preimage_mem R h)).of_comp_iff' _).mp hb

/-- 構成20.8 の原始条件だけから輸送による安全性の保存・反映が従う。 -/
theorem safe_iff : N.Safe (a.transport R) ↔ M.Safe R := by
  refine ⟨fun h => ?_, a.safe_transport R⟩
  have k := a.symm.safe_transport _ h
  rwa [a.symm_transport] at k

/-- 定理20.9 の自然な選択に使う極大性の輸送。 -/
theorem maximal_transport (hm : Maximal M.Safe R) : Maximal N.Safe (a.transport R) := by
  refine ⟨a.safe_transport R hm.1, ?_⟩
  intro Q hQ hle
  have h := a.symm.transport_mono hle
  rw [a.symm_transport] at h
  have k := a.transport_mono (hm.2 (a.symm.safe_transport Q hQ) h)
  rwa [a.transport_symm] at k

/-- 原始表の同型が極大安全元を両方向に移す。 -/
theorem maximal_iff : Maximal N.Safe (a.transport R) ↔ Maximal M.Safe R := by
  refine ⟨fun h => ?_, a.maximal_transport R⟩
  have k := a.symm.maximal_transport _ h
  rwa [a.symm_transport] at k

end SHIGURE.Coarsening.Table.Iso
