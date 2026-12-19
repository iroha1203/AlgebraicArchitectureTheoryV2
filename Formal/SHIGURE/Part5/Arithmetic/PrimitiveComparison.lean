import Formal.SHIGURE.Part5.Arithmetic.PrimitiveVertex
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveScript

/-!
# 定理16.29　辺輸送から生成する許可複体の比較

## Implementation notes

型の宇宙が異なる二つの塔でも計算するため第11章の Comparison に値を取る。基準操作を送る条件は原始比較と照合する段階でのみ必要になる。
-/

open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n'
noncomputable section
namespace SHIGURE.Ariadne.Integral
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  (φ : ∀ x, R.A x →+ R'.A x)
variable (h : ∀ e : Edge V, ∀ a : R.A e.1,
  φ e.2.1 (R.edgeRho e a) = R'.edgeRho e (φ e.1 a))
  (L : Layout K) (S : Set L.Candidate)

/-- 定理16.29 のセル写像を第11章の持ち上げた項に作用させる。 -/
private def upMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (g : A →+ B) :
    ULift.{u} A →+ ULift.{v} B :=
  AddEquiv.ulift.symm.toAddMonoidHom.comp (g.comp AddEquiv.ulift.toAddMonoidHom)

/-- 定理16.29 の各次数の比較。許可部分と固定部分を保つ成分を使う。 -/
def sendTerm : ∀ n : ℕ, L.terms R S n →+ L.terms R' S n
  | 0 => upMap (sendZero φ h L S)
  | 1 => upMap (sendOne φ L S)
  | 2 => upMap (sendTwo φ L)
  | 3 => upMap (sendThree φ L)
  | _+4 => 0

/-- 定理16.29 の辺条件 h のもとで、許可部分に制限した微分とも可換する。 -/
theorem sendTerm_square (n : ℕ) (z : L.terms R S n) :
    L.maps R' S n (sendTerm φ h L S n z) =
      sendTerm φ h L S (n+1) (L.maps R S n z) := by
  match n with
  | 0 => exact congrArg ULift.up (Subtype.ext (send_d0 φ h z.down.val).symm)
  | 1 => exact congrArg ULift.up (Subtype.ext (send_d1 φ h K z.down.val).symm)
  | 2 => exact congrArg ULift.up (Subtype.ext (send_d2 φ h K z.down.val).symm)
  | _+3 => rfl

/-- 定理16.29 の指定比較。二つの枠に対して同じ型付きセルと許可範囲を取る。 -/
def induced (H : Frame K R) (H' : Frame K R') :
    TowerMap.Comparison (L.scopedComplex H S) (L.scopedComplex H' S) where
  app := sendTerm φ h L S
  square n z := by
    rw [Layout.scoped_d, Layout.scoped_d]
    exact sendTerm_square φ h L S n z

end SHIGURE.Ariadne.Integral
