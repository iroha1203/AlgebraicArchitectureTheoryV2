import Formal.SHIGURE.Part5.Diagnostics.PeriodPair
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# 定理16.15　第一座標だけでは検出できない類

## Implementation notes

本文の体 Λ 上で、次数 1 に Λ² を置く単項複体により H¹ ≃ Λ² を実現する。
コホモロジーの同型は mathlib の単項複体の標準同型を使う。双対側では、
完全性から対応する類を選ぶ方法では座標汎関数自体が見えなくなるので、
各射影を直接双対サイクルにして、同じ複体上で二通りの周期の選び方を比較する。
-/

open CategoryTheory HomologicalComplex Module

universe v
noncomputable section
namespace SHIGURE.Diagnostic.Period.Plane

variable (Λ : Type v) [Field Λ]

/-- 定理16.15 の反例の複体。本文の体上の平面を次数 1 に置き、微分はすべて零とする。 -/
abbrev complex : CochainComplex (ModuleCat.{v} Λ) ℤ :=
  (single _ (ComplexShape.up ℤ) 1).obj (ModuleCat.of Λ (Λ × Λ))

/-- 定理16.15 の各項の有限次元性。平面の有限生成性と他の次数の零性から従う。 -/
theorem finite_X (n : ℤ) : Module.Finite Λ ((complex Λ).X n) := by
  by_cases h : n = 1
  · subst n
    change Module.Finite Λ (Λ × Λ)
    infer_instance
  · haveI : Subsingleton ((complex Λ).X n) :=
      ModuleCat.subsingleton_of_isZero
        (isZero_single_obj_X _ _ _ _ h)
    exact Module.Finite.of_surjective (0 : Λ →ₗ[Λ] (complex Λ).X n)
      (fun _ => ⟨0, Subsingleton.elim _ _⟩)

/-- 定理16.15 の反例の H¹ の座標。単項複体なので標準同型がある。 -/
def coordinates : (complex Λ).homology 1 ≃ₗ[Λ] Λ × Λ :=
  (singleObjHomologySelfIso (ComplexShape.up ℤ) 1 (ModuleCat.of Λ (Λ × Λ))).toLinearEquiv

/-- 定理16.15 の `coordinates` の API。単項複体の標準射に沿って閉元の座標を読む。 -/
theorem coordinates_classOf (x : Closed (complex Λ) 1) :
    coordinates Λ (classOf (complex Λ) 1 x) =
      (singleObjXSelf (ComplexShape.up ℤ) 1 (ModuleCat.of Λ (Λ × Λ))).hom x.val := by
  change ((cocyclesIso (complex Λ) 1).inv ≫ (complex Λ).homologyπ 1 ≫
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 1 (ModuleCat.of Λ (Λ × Λ))).hom) x = _
  rw [homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom,
    ← Category.assoc, cocyclesIso_inv_iCycles]
  rfl

/-- 定理16.15 の反例の双対サイクル。直前の微分が零なので任意の線形汎関数が使える。 -/
def cycle (φ : Dual Λ (Λ × Λ)) : Cycle (complex Λ) 1 :=
  ⟨φ.comp (singleObjXSelf (ComplexShape.up ℤ) 1 (ModuleCat.of Λ (Λ × Λ))).hom.hom, by
    apply LinearMap.ext
    intro y
    exact map_zero (φ.comp (singleObjXSelf (ComplexShape.up ℤ) 1
      (ModuleCat.of Λ (Λ × Λ))).hom.hom)⟩

/-- 定理16.15 の `cycle` の API。代表元公式により周期は平面上の汎関数の値に一致する。 -/
theorem pairing_cycle (φ : Dual Λ (Λ × Λ)) (x : (complex Λ).homology 1) :
    pairing (complex Λ) 1 x (chainClass _ 1 (cycle Λ φ)) = φ (coordinates Λ x) := by
  obtain ⟨u, rfl⟩ := classOf_surjective (complex Λ) 1 x
  rw [pairing_class, coordinates_classOf]
  rfl

/-- 定理16.15 の反例で選ぶ第一座標のサイクル。閉性は `cycle` が与える。 -/
def first : Cycle (complex Λ) 1 := cycle Λ (LinearMap.fst Λ Λ Λ)

/-- 定理16.15 の反例に補う第二座標のサイクル。閉性は `cycle` が与える。 -/
def second : Cycle (complex Λ) 1 := cycle Λ (LinearMap.snd Λ Λ Λ)

/-- 定理16.15 の `first` の周期。射影による評価は `pairing_cycle` の特殊化。 -/
theorem pairing_first (x : (complex Λ).homology 1) :
    pairing (complex Λ) 1 x (chainClass _ 1 (first Λ)) = (coordinates Λ x).1 :=
  pairing_cycle Λ (LinearMap.fst Λ Λ Λ) x

/-- 定理16.15 の `second` の周期。射影による評価は `pairing_cycle` の特殊化。 -/
theorem pairing_second (x : (complex Λ).homology 1) :
    pairing (complex Λ) 1 x (chainClass _ 1 (second Λ)) = (coordinates Λ x).2 :=
  pairing_cycle Λ (LinearMap.snd Λ Λ Λ) x

/-- 定理16.15 直後の反例。本文の体では 1 ≠ 0 なので、第一周期の消える
(0,1) の類が非零であることを第二周期で確認できる。 -/
theorem first_misses_second :
    let x := (coordinates Λ).symm (0, 1)
    x ≠ 0 ∧ pairing (complex Λ) 1 x (chainClass _ 1 (first Λ)) = 0 ∧
      pairing (complex Λ) 1 x (chainClass _ 1 (second Λ)) = 1 := by
  dsimp only
  rw [pairing_first, pairing_second, LinearEquiv.apply_symm_apply]
  refine ⟨?_, rfl, rfl⟩
  rw [Ne, LinearEquiv.map_eq_zero_iff]
  exact fun h => one_ne_zero (congrArg Prod.snd h)

/-- 定理16.15 直後の判定の肯定例。本文と同じ平面で二つの周期を合わせると、
座標同型の単射性により任意の類の零性を判定できる。 -/
theorem eq_zero_iff_both (x : (complex Λ).homology 1) :
    x = 0 ↔ pairing (complex Λ) 1 x (chainClass _ 1 (first Λ)) = 0 ∧
      pairing (complex Λ) 1 x (chainClass _ 1 (second Λ)) = 0 := by
  rw [pairing_first, pairing_second, ← (coordinates Λ).map_eq_zero_iff]
  exact Prod.ext_iff

end SHIGURE.Diagnostic.Period.Plane
