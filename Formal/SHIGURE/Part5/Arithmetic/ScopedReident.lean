import Formal.SHIGURE.Part5.Arithmetic.ScopedDifference
import Formal.SHIGURE.Part5.Arithmetic.BasedCriterion
import Formal.SHIGURE.Part5.Arithmetic.MetricStandard

/-!
# 構成16.28　整数再同定の判定

## Implementation notes

再同定を許可された零次群からの像として検査する。周囲の全頂点座標を使うと、禁止辺の値を変えてしまう再同定まで許してしまうため、同じ許可範囲の複体で定理C.5 を使う。
-/

open CategoryTheory Module
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral
open SHIGURE.Exhaustion
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (L : Layout K) (H : Frame K R) (S : Set L.Candidate)

open SHIGURE.Diagnostic SHIGURE.IntegerRegulator

variable (A B : Repair H L S) (G : SHIGURE.IntegerRegulator.Metric (complex L H S))
    [DecidableEq (G.Index 0)] [DecidableEq (G.Index 1)]

local notation "Cₛ" => complex L H S
local notation "z₁" => difference L H S A B
local notation "g₁" => modulus (differential Cₛ 1 (G.basis 0) (G.basis 1))

/-- 構成16.28 の次数 1 の再同定判定。本文の同じ許可範囲で二つの修復を取り、
零次と一次の整数基底で法を決める。添字の等号判定は古典論で取れる。 -/
theorem reident_iff_harmonic_and_residues :
    Nonempty (A ⟶ B) ↔
      harmonicPart Cₛ 1 (G.coord 0) (G.coord 1) (G.coord 2) z₁ = 0 ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ g₁ → ¬ p ^ (α+1) ∣ g₁ →
        classOf (changeRing Cₛ (ZMod (p ^ α))) 1
          (extendCycle Cₛ 1 (ZMod (p ^ α)) z₁) = 0 :=
  (reident_iff L H S A B).trans
    (integral_iff_harmonic_and_residues Cₛ 1 (G.coord 0) (G.coord 1) (G.coord 2)
      (G.basis 0) (G.basis 1) z₁)

end SHIGURE.Ariadne.Integral
