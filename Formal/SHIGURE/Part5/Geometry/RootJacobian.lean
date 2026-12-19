import Formal.SHIGURE.Part5.Geometry.RootUnique

/-!
# 補題D.1・D.6　冪等元方程式の線形化

## Implementation notes

有限基底の選択に依らない乗算によって線形化を与え、座標行列の逆を求める代わりに
線形化を二回合成する。剰余標数が 2 でも除算は不要である。
-/

noncomputable section
namespace SHIGURE.FiniteRoot
variable {E : Type*} [CommRing E]

/-- 補題D.6 の方程式の増分は線形項と二次項に分かれる。 -/
theorem idempotent_increment (e v : E) :
    (e + v)^2 - (e + v) - (e^2 - e) = (2 * e - 1) * v + v^2 := by ring

/-- 補題D.6 の冪等元での線形項は自分自身を逆に持つ。 -/
theorem idempotent_involutive {e : E} (he : IsIdempotentElem e) :
    Function.Involutive (fun v => (2 * e - 1) * v) := by
  intro v
  dsimp only
  rw [← mul_assoc, ← sq, sq_two_mul_sub_one_of_isIdempotentElem he, one_mul]

/-- 補題D.6 の有限自由代数上のヤコビアン。可逆性には有限性も自由性も不要。 -/
def jacobian (A : Type*) [CommRing A] [Algebra A E] {e : E} (he : IsIdempotentElem e) :
    E ≃ₗ[A] E where
  toFun v := (2 * e - 1) * v
  invFun v := (2 * e - 1) * v
  left_inv := idempotent_involutive he
  right_inv := idempotent_involutive he
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

/-- 補題D.6 の冪等元方程式の線形化の評価式。 -/
theorem jacobian_apply (A : Type*) [CommRing A] [Algebra A E] {e : E}
    (he : IsIdempotentElem e) (v : E) : jacobian A he v = (2 * e - 1) * v := rfl

/-- 補題D.6 の冪等元方程式の線形化の逆の評価式。 -/
theorem jacobian_symm_apply (A : Type*) [CommRing A] [Algebra A E] {e : E}
    (he : IsIdempotentElem e) (v : E) : (jacobian A he).symm v = (2 * e - 1) * v := rfl

end SHIGURE.FiniteRoot
