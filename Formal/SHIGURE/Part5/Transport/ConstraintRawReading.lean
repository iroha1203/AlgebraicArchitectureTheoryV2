import Formal.SHIGURE.Part5.Transport.ConstraintRawRules
import Formal.SHIGURE.Part5.Transport.ConstraintRawGroupoid

/-!
# 構成14.10c　生記録からの規則と比較語の輸送

## Implementation notes

第8章の組立規則を保ったまま、出力型と比較の作用を許容性の検査前まで拡げる。
比較語の関係は単一の比較への評価の忠実性から導く。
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

variable [Algebra k R] [Algebra k S]
variable (D : Input k) (E : Equations D)
    (h : Closed D E R) (h' : Closed D E S)
    (a : Invariant D E R) (a' : Invariant D E S)

/-- 全生記録を出力型に持つ定義8.1 の規則。 -/
def rawRules (a : Invariant D E R) :
    letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
      rawGroupoid D E h
    Rules (rawData D R) (.atom (indexedDiagramRuleShape D.spec).outputType) := by
  letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
    rawGroupoid D E h
  exact {
    Q := rawQ D R
    invariant f := a f.property
    syntaxData := recordComparisonPresentation (rawData D R)
    witness x := x }

/-- 規則の解釈と比較の対象の照合に使う等式。 -/
private theorem align {C : Type*} [Category C] {x y x' y' : C}
    (p : x' = x) (q : y' = y) (f : x ⟶ y) :
    f ≫ eqToHom q.symm = eqToHom p.symm ≫ (eqToHom p ≫ f ≫ eqToHom q.symm) := by
  cases p
  simp

/-- 構成14.10c の設定14.9(1)。全生記録で係数写像と生成比較の作用を結ぶ。 -/
def rawReading (b : R →ₐ[k] S) :
    letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
      rawGroupoid D E h
    letI : Groupoid.{u} ((rawData D S).Data (indexedDiagramRuleShape D.spec).outputType) :=
      rawGroupoid D E h'
    Solution.Reading (rawRules D E h a) (rawRules D E h' a') := by
  letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
    rawGroupoid D E h
  letI : Groupoid.{u} ((rawData D S).Data (indexedDiagramRuleShape D.spec).outputType) :=
    rawGroupoid D E h'
  let c : Comparisons (rawChange D b) := {
    send f := ⟨_,matchesAll_map D E b f.property⟩
    identity x := Subtype.ext (Label.map_identity b.toRingHom x.index)
    composition f g := Subtype.ext (Label.map_trans b.toRingHom f.val g.val) }
  let g : RuleComparisonMap (rawChange D b)
      (RuleComparisonGraph.recordArrows (rawData D R))
      (RuleComparisonGraph.recordArrows (rawData D S)) := {
    onGenerator {x y} f :=
      eqToHom ((rawChange D b).eval_candidate x) ≫ c.send f ≫
        eqToHom ((rawChange D b).eval_candidate y).symm }
  have sound : GeneratorTransportSound g c.raw (fun _ => rfl) := by
    intro x y f
    exact align ((rawChange D b).eval_candidate x) ((rawChange D b).eval_candidate y) (c.send f)
  exact {
    θ := rawChange D b
    preserves := raw_preserves D b
    witnesses _ := rfl
    comparisons := c
    generators := g
    relations := recordComparisonPreservesRelations (rawChange D b) g c.raw (fun _ => rfl) sound
    sound := sound }

end SHIGURE.Transport.Constraint
