import Formal.SHIGURE.Part5.Transport.ModeCopying
import Formal.SHIGURE.Part5.Transport.ModeProbe
import Formal.SHIGURE.Part5.Transport.ModeTheory
import Formal.SHIGURE.Part5.Transport.ModeTransport

/-!
# 定理14.5　局所分裂した複製モデルの完全輸送

## Implementation notes

元の表示の理論から層のモデルを作る。相対テストに移るのは指定した原始入力と
値を扱うときに限る。テストでの読み出しを変えても、実現とその必須 Law の
意味を変えない。全ての許可射を第7章のモデル引き戻しで扱う。
-/

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.SemanticChanges
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.CopyingTest

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) (l : ∀ a, Probe.Labels (r.obj a).lang)
  (X : Scheme.{u}) (U : (Over X)ᵒᵖ)

/-- 任意の許可圏の各理論で、第7章の局所分裂モデルと全ての射を使う。 -/
abbrev models :=
  (r ⋙ Base.vocabulary K ⋙ Vocabulary.theory I).op ⋙ CopyingTheory.copyingRows.row (op X)

/-- テストの各切断で指定事実を読む。 -/
def row : Row (Probe.functor r l) (models r X) where
  read a := sectionRead (r.obj a).lang.P.theory U
  holds a A := Probe.structure_only _ (l a) (A.obj.sections U)
  square {a b} f := square (S := (r.obj a).lang.P.theory) (T := (r.obj b).lang.P.theory)
    (r.map f).lang.names (r.map f).lang.derives X U

/-- 任意の相対テストでの、指定を含む複製実現の随伴同値。 -/
def transport {a b : J} (e : a ≅ b) :
    (row r l X U).projection.Fiber a ≌ (row r l X U).projection.Fiber b :=
  (row r l X U).transport e

/-- 逆の名前による再添字づけ後の実現は層において全必須 Law を満たす。 -/
theorem laws (A : (row r l X U).Object) {b : J} (e : A.data.obj.base ≅ b)
    (i : (r.obj b).lang.P.theory.LawName) :
    ((row r l X U).canonical A e).obj.fiber.obj.holdsLaw ((r.obj b).lang.P.theory.law i) :=
  ((row r l X U).canonical A e).obj.fiber.property.2 i

end SHIGURE.Transport.Exact.CopyingTest
