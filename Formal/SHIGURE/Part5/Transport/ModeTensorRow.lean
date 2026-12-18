import Formal.SHIGURE.Part5.Transport.ModeTensorTheory
import Formal.SHIGURE.Part5.Transport.ModeProbe
import Formal.SHIGURE.Part5.Transport.ModeTransport

/-!
# 定理14.5　テンソル Law モデルの完全輸送

## Implementation notes

必須 Law はテンソルの圏での等式であり、係数代数で評価する。
原始評価事実にはモデルの多重線形写像の各入力における値を使う。
第7章の全ての線形構造保存射を含めて名前変更と比較する。
-/

open CategoryTheory Opposite
open SHIGURE.SemanticChanges.TensorTheory SHIGURE.TensorRealization
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.TensorTest

variable {k : Type u} [CommRing k] {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) (l : ∀ a, Probe.Labels (r.obj a).lang)
  (L : ∀ a, Equations k (r.obj a).lang.P.signature) (d : Permitted r L)
  (R : CommAlgCat.{u} k)

/-- 第7章の全モデルと射を固定係数で引き戻す。 -/
abbrev models := (theories r L d).op ⋙ (tensorRows k).row R

/-- 許可されたテンソルの原始対応と評価の整合。 -/
def row : Row (Probe.functor r l) (models r L d R) where
  read a := tensorRead (L a).presentation R
  holds a A := Probe.structure_only _ (l a) (TensorTerm.nativeStructure A.obj)
  square {a b} f := square (P := (L a).presentation) (Q := (L b).presentation)
    (r.map f).lang.names (named r L d f) rfl R

/-- 指定事実を伴うテンソル実現の随伴同値。 -/
def transport {a b : J} (e : a ≅ b) :
    (row r l L d R).projection.Fiber a ≌ (row r l L d R).projection.Fiber b :=
  (row r l L d R).transport e

/-- 輸送したテンソルモデルは固定係数への特殊化を施した全ての必須式を満たす。 -/
theorem laws (A : (row r l L d R).Object) {b : J} (e : A.data.obj.base ≅ b)
    (i : (L b).LawName) :
    (((L b).law i).mapScalars (algebraMap k R)).holds
      ((row r l L d R).canonical A e).obj.fiber.obj :=
  ((row r l L d R).canonical A e).obj.fiber.property i

end SHIGURE.Transport.Exact.TensorTest
