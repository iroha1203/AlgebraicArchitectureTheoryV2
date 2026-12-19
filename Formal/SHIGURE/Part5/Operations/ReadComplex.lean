import Formal.SHIGURE.Part5.Operations.ReadVisible
import Mathlib.Algebra.Module.ULift

/-!
# 構成16.12　両係数の比較に使う整数加群複体

## Implementation notes

実際の操作の側を診断と同じ宇宙に移し、診断側では整数スカラーに制限する。両側を同じ加群の圏で比較できるので定理16.20 にも適用できる。
両側の宇宙を初めから共通に固定すると Law 値の型の大きさによって実際の操作の入力まで制限される。
そこで実複体の座標だけを ULift で移して同じ頂点差を保つ。
-/

open CategoryTheory
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop} (h : Preserves D R)
  (Λ : Type r) [CommRing Λ]

/-- 構成16.12 の頂点差を比較用の宇宙で表す。 -/
def raisedDiff (M : Cells.{z}) (B : L × S → L × S → Prop) :
    ULift.{v} (M.V → Moves B) →ₗ[ℤ] ULift.{v} (M.E → Moves B) :=
  ULift.moduleEquiv.symm.toLinearMap.comp ((diff M B).comp ULift.moduleEquiv.toLinearMap)

/-- 構成16.12 の実際の複体を同じ頂点差で比較用の宇宙に置く。 -/
def raised (M : Cells.{z}) (B : L × S → L × S → Prop) :
    ShortComplex (ModuleCat.{max z u v} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (raisedDiff.{u,v,z} M B))
    (0 : _ ⟶ ModuleCat.of ℤ PUnit.{max u v z + 1}) Limits.comp_zero

/-- 構成16.12 の整数での表示。定義16.1 の診断複体のスカラーを制限する。 -/
def integralView : ShortComplex (ModuleCat.{max u v r z} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom ((Family.d0 P.visible Λ).restrictScalars ℤ))
    (ModuleCat.ofHom ((Family.d1 P.visible Λ).restrictScalars ℤ))
    (ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun (Family.square P.visible Λ) x))

/-- 構成16.12 の比較用の実複体の頂点差は元の微分から移したもの。 -/
theorem raised_d_zero (M : Cells.{z}) (B : L × S → L × S → Prop) (n : M.V → Moves B) :
    (Three.complex (raised.{u,v,z} M B)).d 0 1 (ULift.up n) = ULift.up (diff M B n) := by
  rw [Three.d_zero]
  rfl

/-- 構成16.12 の比較用の実複体の第二微分は零。 -/
theorem raised_d_one (M : Cells.{z}) (B : L × S → L × S → Prop) :
    (Three.complex (raised.{u,v,z} M B)).d 1 2 = 0 := Three.d_one _

/-- 構成16.12 でのスカラー制限は定義16.1 の第一微分を変えない。 -/
theorem integralView_d_zero (x : Family.C0 P.visible Λ) :
    (Three.complex (integralView P Λ)).d 0 1 x = (P.complex Λ).d 0 1 x := by
  rw [Three.d_zero]
  change _ = (Family.complex P.visible Λ).d 0 1 x
  rw [Family.complex_d_zero]
  rfl

/-- 構成16.12 でのスカラー制限は定義16.1 の第二微分を変えない。 -/
theorem integralView_d_one (y : Family.C1 P.visible Λ) :
    (Three.complex (integralView P Λ)).d 1 2 y = (P.complex Λ).d 1 2 y := by
  rw [Three.d_one]
  change _ = (Family.complex P.visible Λ).d 1 2 y
  rw [Family.complex_d_one]
  rfl

end SHIGURE.Diagnostic.Operation
