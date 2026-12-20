import Formal.SHIGURE.Part5.Geometry.JumpSupport

/-!
# 例16.11　台帳の係数の二つの配置

## Implementation notes

分割台帳の操作で読む第二成分の係数をパラメータとして受け取る。
値が零でも、辺に置かれた Source 自体は合流させない。
評価式は一つなので添字を Unit とし、係数の評価先には幾何点の体の宇宙移動を許す。
-/

open CategoryTheory
open SHIGURE.Diagnostic.Gluing
noncomputable section
universe u v r
namespace SHIGURE.Diagnostic.Jump

variable {W : Type v} [Zero W]

/-- 例16.11 の増加例。辺 0 と 1 は原始定数、辺 2 は台帳の係数を読む。 -/
def rising (t : W) (_ : Unit) (s : Fin 3 × Unit) : W := if s.1 = 2 then t else 0

/-- 例16.11 の減少例。各辺で原始定数と台帳の係数を一度ずつ読む。 -/
def falling (t : W) (_ : Unit) (s : Fin 3 × Bool) : W := if s.2 then t else 0

/-- 例16.11 の増加例の係数を読む条件。 -/
theorem rising_apply (t : W) (l : Unit) (s : Fin 3 × Unit) :
    rising t l s = if s.1 = 2 then t else 0 := rfl

/-- 例16.11 の減少例の係数を読む条件。 -/
theorem falling_apply (t : W) (l : Unit) (s : Fin 3 × Bool) :
    falling t l s = if s.2 then t else 0 := rfl

variable {J : Type} [Finite J] (a : Unit → Fin 3 × J → W)

/-- 例16.11 の定義16.1 の入力。支持は同じ辺の両端から取る。 -/
abbrev diagram := Scalar.input a (support J) (mono J)

omit [Zero W] in
/-- 例16.11 の一つのラベルについて、閉路の可視性を各辺の Source の存在に戻す。 -/
theorem full_iff (i : Label (Scalar.data a).value) :
    Full (ofInput (diagram a)) i ↔ ∀ j : Fin 3, ∃ u : J, a i.1 (j,u) = i.2.val := by
  apply forall_congr'
  intro j
  refine (Scalar.seen_iff a (support J) (mono J) i.1 i.2 ((support J).e j)).trans ?_
  constructor
  · rintro ⟨⟨k,u⟩, hk, he⟩
    change k = j at hk
    exact ⟨u, hk ▸ he⟩
  · rintro ⟨u,he⟩
    exact ⟨(j,u), rfl, he⟩

end SHIGURE.Diagnostic.Jump
