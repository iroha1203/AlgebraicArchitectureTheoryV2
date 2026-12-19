import Formal.SHIGURE.Part5.Arithmetic.PrimitiveComparison
import Formal.SHIGURE.Part5.Arithmetic.ScopedStandard
import Formal.SHIGURE.Part5.Arithmetic.ReflectionFinite

/-!
# 定理16.29　原始操作から生成した比較の次数 2 の有限判定

## Implementation notes

構成16.28 と同じ零延長関手を第11章の許可複体の比較に適用する。
比較を別の行列で指定すると、辺の核輸送から生成した写像との一致が保証されない。
二つの塔の射の宇宙を共通に取り、同じ整数加群の圏で比較する。
整数核の基底は元の面と目標の許可辺の基底から生成し、調和射影には元の標準内積を使う。
-/

open CategoryTheory Module
universe u v w t i j m n s r w' i' j' m' n'
noncomputable section
namespace SHIGURE.Ariadne.Integral
open SHIGURE.IntegerRegulator SHIGURE.IntegerRegulator.Reflection SHIGURE.Diagnostic
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  (φ : ∀ x, R.A x →+ R'.A x)
  (h : ∀ e : Edge V, ∀ a : R.A e.1,
    φ e.2.1 (R.edgeRho e a) = R'.edgeRho e (φ e.1 a))
  (L : Layout K) (S : Set L.Candidate) (H : Frame K R) (H' : Frame K R')

/-- 定理16.29 の指定比較 `F_S`。同じ型付きセルと許可範囲で辺輸送を保つ核写像から、
構成16.28 の整数複体の射を作る。 -/
def inducedMap : complex L H S ⟶ complex L H' S :=
  Exhaustion.regrade.map (induced φ h L S H H').native

open scoped Classical
variable (f : K.IsFinite)
  (r : V → ℕ) (b : ∀ x, Basis (Fin (r x)) ℤ (R.A x))
  (r' : V → ℕ) (b' : ∀ x, Basis (Fin (r' x)) ℤ (R'.A x))

local notation "Cₛ" => complex L H S
local notation "Fₛ" => inducedMap φ h L S H H'
local notation "Gₛ" => metric L H S f r b
local notation "Gₜ" => metric L H' S f r' b'

/-- 定理16.29 の次数 2 の条件 1 と 2。辺条件と構成16.28 の有限セル・頂点基底から、
`inducedMap` の整数核基底対の第一成分が元の微分像に入るかを検査する。 -/
theorem induced_reflects_iff_range :
    Reflects Fₛ 2 ↔
      ∀ l, (kernelBasis Fₛ 2 (Metric.basis Gₛ 2) (Metric.basis Gₜ 1) l).val.1 ∈
        LinearMap.range ((Cₛ).d 1 2).hom :=
  reflects_iff_finite_range Fₛ 2 (Metric.basis Gₛ 2) (Metric.basis Gₜ 1)

/-- 定理16.29 の次数 2 の条件 1 と 3。辺条件と構成16.28 の有限セル・頂点基底から、
`inducedMap` の同じ整数核基底対に元の標準内積と法による調和・素数冪検査を適用する。 -/
theorem induced_reflects_iff_checks :
    let G := Gₛ
    let G' := Gₜ
    let F := Fₛ
    Reflects F 2 ↔ ∀ l,
      let z := first F 2 (kernelBasis F 2 (G.basis 2) (G'.basis 1) l)
      let g := modulus (differential Cₛ 2 (G.basis 1) (G.basis 2))
      harmonicPart Cₛ 2 (G.coord 1) (G.coord 2) (G.coord 3) z = 0 ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ g → ¬ p ^ (α+1) ∣ g →
        classOf (changeRing Cₛ (ZMod (p ^ α))) 2
          (extendCycle Cₛ 2 (ZMod (p ^ α)) z) = 0 := by
  intro G G' F
  clear_value G G' F
  exact reflects_iff_finite_checks F 2 (G.coord 1) (G.coord 2) (G.coord 3)
    (G.basis 1) (G.basis 2) (G'.basis 1)

end SHIGURE.Ariadne.Integral
