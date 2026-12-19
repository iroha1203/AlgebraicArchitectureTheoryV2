import Formal.SHIGURE.Part5.Arithmetic.ScopedDegree
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# 構成16.28　式 (11.1) の核輸送の整数行列

## Implementation notes

設定11.1 の辺の全単射性から `Frame.rhoEquiv` が与える経路同型を、
構成16.28 の各頂点の整数基底で表示する。行と列に終点と始点それぞれの
基底添字を残す。共通の添字で正方行列を作るには基底間の余分な同定が要る。
逆行列も同じ同型の逆から取り、経路を逆向きにたどれるという仮定を避ける。
-/

open CategoryTheory Module Quiver
open scoped Matrix
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (H : Frame K R) (r : V → ℕ) (b : ∀ x, Basis (Fin (r x)) ℤ (R.A x))
  {x y z : V}

/-- 構成16.28 の整数基底で式 (11.1) の経路輸送を表示する。辺には `e.toPath` を使う。 -/
def rhoMatrix (a : Path x y) : Matrix (Fin (r y)) (Fin (r x)) ℤ :=
  LinearMap.toMatrix (b x) (b y) (H.rhoEquiv a).toIntLinearEquiv.toLinearMap

/-- 構成16.28 の逆行列。設定11.1 の全単射性から得る逆写像も整数線形である。 -/
def rhoInvMatrix (a : Path x y) : Matrix (Fin (r x)) (Fin (r y)) ℤ :=
  LinearMap.toMatrix (b y) (b x) (H.rhoEquiv a).toIntLinearEquiv.symm.toLinearMap

/-- 構成16.28 の始点での逆行列の検証。設定11.1 から得た同型に左逆を使う。 -/
theorem rhoInvMatrix_mul_rhoMatrix (a : Path x y) :
    rhoInvMatrix H r b a * rhoMatrix H r b a = 1 := by
  rw [rhoInvMatrix, rhoMatrix, ← LinearMap.toMatrix_comp, LinearEquiv.symm_comp,
    LinearMap.toMatrix_id]

/-- 構成16.28 の終点での逆行列の検証。設定11.1 から得た同型に右逆を使う。 -/
theorem rhoMatrix_mul_rhoInvMatrix (a : Path x y) :
    rhoMatrix H r b a * rhoInvMatrix H r b a = 1 := by
  rw [rhoInvMatrix, rhoMatrix, ← LinearMap.toMatrix_comp, LinearEquiv.comp_symm,
    LinearMap.toMatrix_id]

/-- 構成16.28 の経路和に使う座標公式。指定基底での積を式 (11.1) の作用に戻す。 -/
theorem rhoMatrix_mulVec (a : Path x y) (v : R.A x) :
    rhoMatrix H r b a *ᵥ (b x).equivFun v = (b y).equivFun (R.rho a v) :=
  LinearMap.toMatrix_mulVec_repr (b x) (b y) (H.rhoEquiv a).toIntLinearEquiv.toLinearMap v

/-- 構成16.28 の経路積の初期値。式 (11.1) の空経路での作用から従う。 -/
theorem rhoMatrix_nil (x : V) : rhoMatrix H r b (.nil : Path x x) = 1 := by
  rw [rhoMatrix, ← LinearMap.toMatrix_id (b x)]
  apply congrArg (LinearMap.toMatrix (b x) (b x))
  exact LinearMap.ext fun v => R.rho_nil v

/-- 構成16.28 の経路積。式 (11.1) の合成則により、後の経路の行列を左から掛ける。 -/
theorem rhoMatrix_comp (a : Path x y) (c : Path y z) :
    rhoMatrix H r b (a.comp c) = rhoMatrix H r b c * rhoMatrix H r b a := by
  unfold rhoMatrix
  rw [← LinearMap.toMatrix_comp]
  apply congrArg (LinearMap.toMatrix (b x) (b z))
  exact LinearMap.ext fun v => R.rho_comp a c v

end SHIGURE.Ariadne.Integral
