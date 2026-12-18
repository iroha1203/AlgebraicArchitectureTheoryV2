import Formal.SHIGURE.Part5.Transport.ModePolynomial
import Formal.SHIGURE.Part5.Transport.ModeTheory
import Formal.SHIGURE.Part5.Transport.ModeTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily

/-!
# 定理14.5　有限局所自由多項式モデルの完全輸送

## Implementation notes

許可圏から第7章の多項式理論への関手を導出可能性から作る。
テストごとの点のモデルでも全ての必須 Law が成り立つので、評価事実の
ために理論の Law を落とす必要がない。モデルの射は加群層の射である。
-/

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.PolynomialRealizations SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.PolynomialTest

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K)
  [∀ a, IsEmpty (r.obj a).lang.P.theory.signature.Rel]
  [∀ a, IsEmpty (r.obj a).lang.P.theory.signature.Partial]
  {X : Scheme.{u}} (W : Scheme.{u}) (q : W ⟶ X)

/-- 原始宣言の対応を多項式理論の解釈とみる。 -/
def theories : J ⥤ PolynomialTheory.{u} where
  obj a := ⟨(r.obj a).lang.P.theory, ⟨inferInstance, inferInstance⟩⟩
  map f := ObjectProperty.homMk (Vocabulary.theoryMap (r.map f).lang)
  map_id a := ObjectProperty.hom_ext _ ((r ⋙ Base.vocabulary K ⋙ Vocabulary.theory I).map_id a)
  map_comp f g := ObjectProperty.hom_ext _ ((r ⋙ Base.vocabulary K ⋙ Vocabulary.theory I).map_comp f g)

/-- 許可圏に沿った第7章の係数固定のモデル族。 -/
abbrev models (X : Scheme.{u}) := (theories r).op ⋙ schemeRows.row (op X)

/-- 任意のテスト上の読み取りと原始名変更との整合。 -/
def row : Row r (models r X) where
  read a := read (r.obj a).lang.P.theory W q
  holds a := read_holds (T := (r.obj a).lang.P.theory) W q
  square {a b} f := square (S := (r.obj a).lang.P.theory) (T := (r.obj b).lang.P.theory)
    (r.map f).lang.names (r.map f).lang.derives W q

/-- 有限局所自由多項式実現を指定入力と値を含めて運ぶ随伴同値。 -/
def transport {a b : J} (e : a ≅ b) :
    (row r W q).projection.Fiber a ≌ (row r W q).projection.Fiber b :=
  (row r W q).transport e

/-- 輸送先での必須 Law は、指定された評価用テスト以外でも成り立つ。 -/
theorem laws (A : (row r W q).Object) {b : J} (e : A.data.obj.base ≅ b)
    (V : Scheme.{u}) (p : V ⟶ X) :
    (r.obj b).lang.P.theory.Holds (((row r W q).canonical A e).obj.fiber.toModel V p).obj :=
  (((row r W q).canonical A e).obj.fiber.toModel V p).property

end SHIGURE.Transport.Exact.PolynomialTest
