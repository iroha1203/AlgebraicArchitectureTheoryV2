import Formal.SHIGURE.Part5.Geometry.JumpRead
import Formal.SHIGURE.Part5.Geometry.ScalarStalk

/-!
# 例16.11　零と一での閉路の可視性

## Implementation notes

幾何点と同じ体を基底に取った増加例の同じ三つの Source と零ラベルを用いる。実際の多項式環からの評価で
三辺目を見られるかどうかを調べる。
-/

open CategoryTheory
open SHIGURE.Diagnostic.Gluing
noncomputable section
universe u v r
namespace SHIGURE.Diagnostic.Jump

open Polynomial

variable {k : Type} [Field k] (b : k[X] →+* k)

/-- 例16.11 の台帳からの読み出しを評価した零ラベル。辺 0 がこれを実現する。 -/
def zeroLabel :
    Label (Scalar.data (Scalar.evalAt (rising X) b)).value :=
  ⟨(), 0, (0,()), by
    change ULift.up (b (if (0 : Fin 3) = 2 then X else 0)) = (0 : ULift.{1} k)
    simp
    rfl⟩

/-- 例16.11 のパラメータ 0 では零ラベルで全辺を一周できる。 -/
theorem full_zero (k : Type) [Field k] :
    Full (ofInput (diagram (Scalar.evalAt (rising X) (evalRingHom (0 : k)))))
      (zeroLabel (evalRingHom 0)) := by
  apply (full_iff _ _).mpr
  intro j
  refine ⟨(), ?_⟩
  apply ULift.ext
  change evalRingHom (0 : k) (rising X () (j,())) = 0
  rw [rising_apply]
  split <;> simp

/-- 例16.11 のパラメータ 1 では辺 2 が欠けるため同じ閉路を一周できない。 -/
theorem not_full_one (k : Type) [Field k] :
    ¬ Full (ofInput (diagram (Scalar.evalAt (rising X) (evalRingHom (1 : k)))))
      (zeroLabel (evalRingHom 1)) := by
  intro h
  obtain ⟨u, hu⟩ := (full_iff _ _).mp h 2
  have e := congrArg ULift.down hu
  change evalRingHom (1 : k) (rising X () (2,u)) = 0 at e
  simp [rising_apply] at e

end SHIGURE.Diagnostic.Jump
