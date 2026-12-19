import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialRules

/-!
# 構成14.10b　規則の写像から生成比較の輸送へ

## Implementation notes

辺の忘却と係数変更では同じ比較表示を用いる。生成元には候補の評価を
運ぶ式を両側に挿入し、意味付けとの両立ではそれらを相殺する。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ Carrier X}
    {P : Carrier X ⥤ Type u} {Q : Carrier Y ⥤ Type u}
open Carrier
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution

variable {d : Bounds V} {b : Bounds L} {N : Paths L ⥤ Carrier Y}
    (θ : RuleMap (data d O P) (data b N Q)) (c : Comparisons θ)

/-- 全ての候補間の線形比較を運ぶ。 -/
def edges : RuleComparisonMap θ (presentation d O P).graph (presentation b N Q).graph where
  onGenerator {x y} e :=
    eqToHom (θ.eval_candidate x) ≫ c.send e ≫ eqToHom (θ.eval_candidate y).symm

/-- 候補の評価と比較の輸送は整合する。 -/
theorem sound : GeneratorTransportSound (edges θ c) c.raw (fun _ => rfl) := by
  intro x y e
  let a := θ.eval_candidate x
  let b' := θ.eval_candidate y
  change c.send e ≫ eqToHom b'.symm = eqToHom a.symm ≫ eqToHom a ≫ c.send e ≫ eqToHom b'.symm
  simp

/-- 許容判定を保つ規則と全比較の写像から設定14.9(1)を構成する。 -/
def toReading (h : ∀ x : History d O P, allowed (original x) →
    allowed (original (d := b) (O := N) (P := Q) (θ.onData shape.outputType x))) :
    Solution.Reading (rules d O P) (rules b N Q) where
  θ := θ
  preserves _ x := h x
  witnesses _ := rfl
  comparisons := c
  generators := edges θ c
  relations _ _ _ _ e := congrArg _ (congrArg _ e)
  sound := sound θ c

end SHIGURE.Transport.Execution.Marked.Poly
