import Formal.SHIGURE.Part5.Geometry.IndicatorActive
import Formal.SHIGURE.Part5.Geometry.ScalarDimension

/-!
# 補題D.2　幾何点での読み出しと局所閉条件

## Implementation notes

定理16.9 の茎の同型を使い、評価と `read` の可換性を Source ごとに確かめる。
小 étale site の茎と座標の宇宙を合わせるため、値を `ULift` で移す。
零・非零の判定は剰余体の埋め込みを選ばず、幾何点の像の素イデアルで行う。
-/

open AlgebraicGeometry CategoryTheory SHIGURE.SmallEtale
noncomputable section
namespace SHIGURE.Diagnostic.Indicator

variable {r : ℕ} {A Ω : Type} [CommRing A] [Field Ω] (g : Fin r → A) (h : A)
  (Λ : Type) [CommRing Λ] (x : Spec (.of Ω) ⟶ Spec (.of A))

/-- 補題D.2 の読み出しに対する定理16.9 の評価の計算規則。幾何点が定める
環準同型の零保存により、余った辺を含めて評価後にも同じ配置を使える。 -/
theorem evalAt_read :
    Scalar.evalAt (readings (read g h)) (atPoint x) =
      readings (read (fun j => ULift.up.{1} (atPoint x (g j))) (ULift.up.{1} (atPoint x h))) := by
  funext l s
  cases s with
  | none => rfl
  | some j =>
    dsimp only [Scalar.evalAt, readings, read_some]
    split
    · rfl
    · rw [map_zero]
      rfl

/-- 補題D.2 の指示条件を補題D.1 の評価準同型の核で判定する補助定理。
任意の体値点で成立し、条件列が空の場合も含む。 -/
theorem eval_iff_ker :
    ((∀ j, ULift.up.{1} (atPoint x (g j)) = 0) ∧ ULift.up.{1} (atPoint x h) ≠ 0) ↔
      ((∀ j, g j ∈ RingHom.ker (atPoint x)) ∧ h ∉ RingHom.ker (atPoint x)) := by
  have e (a : A) : ULift.up.{1} (atPoint x a) = 0 ↔ a ∈ RingHom.ker (atPoint x) :=
    ⟨fun p => congrArg ULift.down p, fun p => ULift.ext _ _ p⟩
  exact and_congr (forall_congr' fun j => e (g j)) (not_congr (e h))

/-- 補題D.2 の剰余体条件を読むための補助定理。体のスペクトルの唯一の点を
与えられた射で送った素イデアルを、補題D.1 の幾何点の復元から計算する。 -/
theorem point_ideal_eq_ker :
    (x (⊥ : PrimeSpectrum Ω)).asIdeal = RingHom.ker (atPoint x) := by
  calc
    _ = (Spec.map (CommRingCat.ofHom (atPoint x)) (⊥ : PrimeSpectrum Ω)).asIdeal := by
      rw [spec_atPoint]
    _ = _ := rfl

/-- 補題D.2 の局所閉条件。体値点での評価の核による条件は、その像が
すべての `g j` の零点であり `h` の零点ではないことと同値になる。 -/
theorem ker_iff_point :
    ((∀ j, g j ∈ RingHom.ker (atPoint x)) ∧ h ∉ RingHom.ker (atPoint x)) ↔
      ((∀ j, g j ∈ (x (⊥ : PrimeSpectrum Ω)).asIdeal) ∧
        h ∉ (x (⊥ : PrimeSpectrum Ω)).asIdeal) := by
  rw [point_ideal_eq_ker]

variable [IsAlgClosed Ω]

/-- 補題D.2 の診断複体の茎。定理16.9 の幾何点と任意の診断係数環を使い、
支持の包含は頂点からの交差生成により `mono` が与える。 -/
abbrev fiber :=
  RootFamily.scalarFiber (readings (read g h)) Λ (support r) (mono r) x

/-- 補題D.2 の幾何点での計算に使う茎の同型。定理16.9 の代数閉体値点と
補題D.2 の任意の診断係数環で、評価後の零条件列と全支持の値を分離する。 -/
def fiberIso :
    fiber g h Λ x ≅
      (diagram (read (fun j => ULift.up.{1} (atPoint x (g j)))
        (ULift.up.{1} (atPoint x h)))).complex Λ := by
  have e := RootFamily.scalarFiberIso (readings (read g h)) Λ (support r) (mono r) x
  rw [evalAt_read] at e
  exact e

end SHIGURE.Diagnostic.Indicator
