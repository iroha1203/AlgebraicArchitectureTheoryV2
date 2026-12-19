import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialLinear
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialPoints

/-!
# 構成14.10b　辺と観測の次数指定と状態写像

## Implementation notes

生成辺と観測の次数を宣言ごとに指定する。合成経路には次数の同じ上限を要求しない。
指定した各状態写像の線形性を生の型で課し、Law と保存式は後で検査する。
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

/-- 各生成辺と観測で独立に指定する次数上限。 -/
structure Bounds (V : Type v) [Quiver.{v} V] where
  /-- 状態の原始操作の次数。 -/
  edge : ∀ {a b : V}, (a ⟶ b) → ℕ
  /-- 原始観測の次数。 -/
  obs : Paths V → ℕ

/-- 一つの操作とその全テスト上での次数。 -/
abbrev degree {A B : Carrier X} (h : A ⟶ B) (d : ℕ) := HasSheafDegreeLE A.obj B.obj d h

/-- 残す位置で次数指定を読み直す。 -/
def Bounds.keep (d : Bounds V) (j : L ⥤q V) : Bounds L :=
  ⟨fun e => d.edge (j.map e),fun a => d.obs ((paths j).obj a)⟩

/-- 同じ観測対象の上で次数指定を満たす生の図式。 -/
structure Within (d : Bounds V) (A : State O) : Prop where
  /-- 各生成辺の係数条件。 -/
  edge : ∀ {a b : V} (e : a ⟶ b), degree (A.left.map ((Paths.of V).map e)) (d.edge e)
  /-- 各原始観測の係数条件。 -/
  obs : ∀ a, degree (A.obs a) (d.obs a)

/-- 生記録の各節に必要な型の条件。 -/
structure Typed (d : Bounds V) (x : Step O P) : Prop where
  /-- 始域の操作と観測。 -/
  src : Within d x.src
  /-- 終域の操作と観測。 -/
  dst : Within d x.dst
  /-- 線形な状態写像。 -/
  state : ∀ a, linearMaps X (x.h a)

variable {d : Bounds V} {A : State O} {x : Step O P}

/-- 保持した生成辺と観測に対応する係数条件を取り出す。 -/
theorem Within.keep (h : Within d A) (j : L ⥤q V) :
    Within (d.keep j) ((State.pull (paths j) O).obj A) :=
  ⟨fun e => h.edge (j.map e),fun a => h.obs ((paths j).obj a)⟩

/-- 各原始係数の変更で次数上限を保つ。 -/
theorem Within.change (h : Within d A) (f : Y ⟶ X) :
    Within d ((Change.states (pull f) O).obj A) :=
  ⟨fun e => bounded f _ (h.edge e),fun a => bounded f _ (h.obs a)⟩

/-- 印と状態写像を残る位置で取る。 -/
theorem Typed.keep (h : Typed d x) (j : L ⥤q V) : Typed (d.keep j) (x.keep j) :=
  ⟨h.src.keep j,h.dst.keep j,fun a => h.state ((paths j).obj a)⟩

/-- 係数変更は両端の次数と状態写像の線形性を保つ。 -/
theorem Typed.change (h : Typed d x) (f : Y ⟶ X) (η : P ⟶ pull f ⋙ Q) :
    Typed d (Change.send (pull f) η x) :=
  ⟨h.src.change f,h.dst.change f,fun a => pull_linear f (h.state a)⟩

end SHIGURE.Transport.Execution.Marked.Poly
