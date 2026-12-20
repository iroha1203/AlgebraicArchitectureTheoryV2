import Formal.SHIGURE.Part5.Geometry.BettiBlock
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# 補題D.4　三項の同じ小行列式の消滅と非消滅

## Implementation notes

一変数の直線上で最初の微分を変数倍、次を零に取る。
点を動かしたとき同じ切断が二つの値を取る例で、特殊化と開条件への接続を確かめる。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Betti

open Polynomial

variable {k : Type*} [Field k]

/-- 補題D.4 の三項の一例。一次元の自由加群の間の変数倍と零写像の直和。 -/
def sample (k : Type*) [Field k] : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) k[X] :=
  block (Matrix.of fun _ _ => X) 0

/-- 補題D.4 の開条件に用いる小行列式は、剰余体への評価で変数の値を与える。 -/
theorem minor_sample (a : k) :
    minor ((sample k).map (evalRingHom a)) (fun _ : Fin 1 => .inl ()) (fun _ => .inl ()) = a := by
  rw [← map_minor]
  simp [minor, sample, block]

/-- 補題D.4 の同じ三項で、変数が 1 の点は一次小行列式の非消滅域に入り、零点は入らない。 -/
theorem sample_test (k : Type*) [Field k] :
    minor ((sample k).map (evalRingHom 1)) (fun _ : Fin 1 => .inl ()) (fun _ => .inl ()) ≠ 0 ∧
    ¬ minor ((sample k).map (evalRingHom 0)) (fun _ : Fin 1 => .inl ()) (fun _ => .inl ()) ≠ 0 := by
  rw [minor_sample, minor_sample]
  exact ⟨one_ne_zero, not_not.mpr rfl⟩

end SHIGURE.Diagnostic.Betti
