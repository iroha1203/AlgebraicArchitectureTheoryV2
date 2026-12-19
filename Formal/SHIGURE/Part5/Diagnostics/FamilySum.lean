import Formal.SHIGURE.Part5.Diagnostics.Family
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Finiteness.Basic

/-!
# 定義16.1　診断複体の直和表示

## Implementation notes

定義16.1 のラベルは有限で、各ラベルの可視セル系は異なってよい。
ラベルを固定した直和因子を `DirectSum.lof` で入れ、依存関数の座標に移す。
微分を直和の普遍性から各次数で作り直すと `Family.complex` との比較を別に要するため、
既存の微分が `DirectSum.lmap` と可換になる線形同型を与える。
ラベルの列挙は `Fintype.ofFinite` で局所的に選ぶ。生成元の計算で用いる
`DecidableEq` は任意であり、必要なら `Classical.typeDecidableEq` で得られる。
-/

open scoped DirectSum ZeroObject
open CategoryTheory.Limits

universe u v w
noncomputable section

namespace SHIGURE.Diagnostic.Family

variable {I : Type u} [Finite I] (X : I → Type v) (K : I → Cells.{v})
  (Λ : Type w) [CommRing Λ]

/-- 定義16.1 の各次数で使う直和表示。有限ラベルなら全ての座標族が有限台を持つ。 -/
def sumEquiv : (⨁ i, (X i → Λ)) ≃ₗ[Λ] (∀ i, X i → Λ) := by
  classical
  letI := Fintype.ofFinite I
  exact DirectSum.linearEquivFunOnFintype Λ I (fun i => X i → Λ)

/-- 定義16.1 の `sumEquiv` の API。任意のラベルで直和の座標を読み出す。 -/
theorem sumEquiv_apply (z : ⨁ i, (X i → Λ)) (i : I) : sumEquiv X Λ z i = z i := rfl

/-- 定義16.1 の `sumEquiv` の API。関数族を直和に戻しても各成分を復元できる。 -/
theorem sumEquiv_symm_apply (z : ∀ i, X i → Λ) (i : I) :
    (sumEquiv X Λ).symm z i = z i :=
  congrFun ((sumEquiv X Λ).apply_symm_apply z) i

section Generators

variable [DecidableEq I]

/-- 定義16.1 の `sumEquiv` の API。直和因子の標準包含を零延長に移す。 -/
theorem sumEquiv_lof (i : I) (x : X i → Λ) :
    sumEquiv X Λ (DirectSum.lof Λ I (fun j => X j → Λ) i x) = Pi.single i x := rfl

/-- 定義16.1 の `sumEquiv` の API。同じラベルへの射影は因子を復元する。 -/
theorem sumEquiv_lof_self (i : I) (x : X i → Λ) :
    sumEquiv X Λ (DirectSum.lof Λ I (fun j => X j → Λ) i x) i = x := by
  rw [sumEquiv_lof, Pi.single_eq_same]

/-- 定義16.1 の `sumEquiv` の API。異なるラベルへの射影は零になる。 -/
theorem sumEquiv_lof_ne {i j : I} (h : j ≠ i) (x : X i → Λ) :
    sumEquiv X Λ (DirectSum.lof Λ I (fun k => X k → Λ) i x) j = 0 := by
  rw [sumEquiv_lof, Pi.single_eq_of_ne h]

end Generators

/-- 定義16.1 の次数 0 の同定。`sumEquiv` の射影公式を頂点に適用する。 -/
abbrev sumEquiv0 : (⨁ i, ((K i).V → Λ)) ≃ₗ[Λ] C0 K Λ :=
  sumEquiv (fun i => (K i).V) Λ

/-- 定義16.1 の次数 1 の同定。`sumEquiv` の射影公式を有向辺に適用する。 -/
abbrev sumEquiv1 : (⨁ i, ((K i).E → Λ)) ≃ₗ[Λ] C1 K Λ :=
  sumEquiv (fun i => (K i).E) Λ

/-- 定義16.1 の次数 2 の同定。`sumEquiv` の射影公式を面に適用する。 -/
abbrev sumEquiv2 : (⨁ i, ((K i).F → Λ)) ≃ₗ[Λ] C2 K Λ :=
  sumEquiv (fun i => (K i).F) Λ

/-- 定義16.1 の第一微分の直和表示。各ラベルの端点差を診断複体の微分に移す。 -/
theorem d0_comp_sumEquiv0 :
    (d0 K Λ).comp (sumEquiv0 K Λ).toLinearMap =
      (sumEquiv1 K Λ).toLinearMap.comp (DirectSum.lmap fun i => (K i).d0 Λ) := by
  apply LinearMap.ext
  intro z
  funext i
  exact (DirectSum.lmap_apply (fun j => (K j).d0 Λ) z i).symm

/-- 定義16.1 の第二微分の直和表示。各ラベルの三辺の交代和を診断複体の微分に移す。 -/
theorem d1_comp_sumEquiv1 :
    (d1 K Λ).comp (sumEquiv1 K Λ).toLinearMap =
      (sumEquiv2 K Λ).toLinearMap.comp (DirectSum.lmap fun i => (K i).d1 Λ) := by
  apply LinearMap.ext
  intro z
  funext i
  exact (DirectSum.lmap_apply (fun j => (K j).d1 Λ) z i).symm

/-- 定義16.1 の次数 0 の有限生成性。有限ラベルと頂点の有限性を使う。 -/
theorem finite_C0 : Module.Finite Λ (C0 K Λ) := inferInstance

/-- 定義16.1 の次数 1 の有限生成性。有限ラベルと辺の有限性を使う。 -/
theorem finite_C1 : Module.Finite Λ (C1 K Λ) := inferInstance

/-- 定義16.1 の次数 2 の有限生成性。有限ラベルと面の有限性を使う。 -/
theorem finite_C2 : Module.Finite Λ (C2 K Λ) := inferInstance

/-- 定義16.1 の零延長を扱う補題。零対象には零元しかないため有限生成である。 -/
private theorem finite_zero : Module.Finite Λ (0 : ModuleCat.{max u v w} Λ) := by
  haveI : Subsingleton (0 : ModuleCat.{max u v w} Λ) :=
    ModuleCat.subsingleton_of_isZero (isZero_zero _)
  infer_instance

/-- 定義16.1 の診断複体の各項は有限生成。三項の外では零対象の有限性を使う。 -/
theorem finite_complex_X : ∀ n : ℤ, Module.Finite Λ ((complex K Λ).X n)
  | 0 => finite_C0 K Λ
  | 1 => finite_C1 K Λ
  | 2 => finite_C2 K Λ
  | .ofNat (_n+3) => finite_zero.{u, v, w} Λ
  | .negSucc _n => finite_zero.{u, v, w} Λ

end SHIGURE.Diagnostic.Family
