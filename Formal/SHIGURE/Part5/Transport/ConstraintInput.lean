import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedNormalForms
import Formal.SHIGURE.Part5.Transport.SolutionRules

/-!
# 構成14.10c　全ての翻訳を含む有限自由な記録

## Implementation notes

第8章の実際の係数候補と行列比較を、同じ翻訳添字で保持する。
規則の最終出力には既に全ての組立条件が課されている。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]

/-- 定義8.5 の有限表示と比較を許す翻訳添字。 -/
structure Input (k : Type u) [CommRing k] where
  /-- 翻訳の添字。 -/
  Index : Type u
  /-- 指定された翻訳間の同型。 -/
  [groupoid : Groupoid.{u} Index]
  /-- 各翻訳で指定する有限表示、次数、Law、固定条件とパラメータ。 -/
  spec : Index → PolynomialDiagramSpec k
  /-- 共有する有限図式形。 -/
  shape : FiniteDiagramPresentation.{u}
  /-- 各表示は同じ頂点、生成辺と関係を持つ。 -/
  same : ∀ i, (spec i).shape = shape
  /-- 翻訳比較が保つ理論、階数、固定名と保持パラメータ。 -/
  original : OriginalDiagramIndex spec shape same

attribute [instance] Input.groupoid

variable (D : Input k) (R : Type u) [CommRing R] [Algebra k R]

/-- 原始算術、全体の組立、翻訳の添字付けを行う第8章の規則。 -/
def data : RuleData (indexedDiagramRuleShape D.spec) := indexedDiagramRules D.spec R

/-- 全ての係数・行列・逆元と翻訳添字を持つ記録。 -/
abbrev Record := (data D R).Data (indexedDiagramRuleShape D.spec).outputType

/-- 比較射には指定された全ての翻訳同型と両向きの行列を使う。 -/
instance records : Groupoid.{u} (Record D R) :=
  indexedCandidateGroupoid (R := R) D.spec D.shape D.same D.original

/-- 構文上の比較には恒等・積・逆の関係式を課す。 -/
def presentation : RulePresentation (data D R) :=
  recordComparisonPresentation (data D R)

end SHIGURE.Transport.Constraint
