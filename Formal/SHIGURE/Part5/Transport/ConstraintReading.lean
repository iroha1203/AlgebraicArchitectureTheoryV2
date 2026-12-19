import Formal.SHIGURE.Part5.Transport.ConstraintDomains

/-!
# 構成14.10c　多項式規則の reading

## Implementation notes

候補の全比較を第8章の行列比較として運ぶ。生成元の評価から関係の保存を導き、
元の添字付き候補を丸ごと保持するので保持パラメータと単元の逆元も失われない。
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
variable [Algebra k R] [Algebra k S] [Algebra k U] (D : Input k)

/-- 第8章の係数記録全体の型と比較表示を持つ規則。 -/
def rules (R : Type u) [CommRing R] [Algebra k R] :
    Rules (data D R) (.atom (indexedDiagramRuleShape D.spec).outputType) where
  Q := admissible D R
  invariant _ := iff_of_true (checked D _) (checked D _)
  syntaxData := presentation D R
  witness x := x

/-- 記録の全比較に作用する第8章の係数変更関手。 -/
def send (b : R →ₐ[k] S) : Record D R ⥤ Record D S :=
  indexedCandidateCoefficientFunctor D.spec D.shape D.same D.original b

/-- 全行列比較を、基底上の値を環射で移した比較へ送る。 -/
def comparisons (b : R →ₐ[k] S) : Comparisons (change D b) where
  send f := (send D b).map f
  identity _ := (send D b).map_id _
  composition _ _ := (send D b).map_comp _ _

/-- 生成候補の正規形と比較射を含む設定14.9(1) の reading。 -/
def reading (b : R →ₐ[k] S) : Solution.Reading (rules D R) (rules D S) where
  θ := change D b
  preserves := preserves D b
  witnesses _ := rfl
  comparisons := comparisons D b
  generators := indexedDiagramCoefficientGeneratorMap D.spec D.shape D.same D.original b
  relations := recordComparisonPreservesRelations (change D b) _
    (comparisons D b).raw (fun _ => rfl)
    (indexedDiagramCoefficientGeneratorMap_sound D.spec D.shape D.same D.original b)
  sound := indexedDiagramCoefficientGeneratorMap_sound D.spec D.shape D.same D.original b

end SHIGURE.Transport.Constraint
