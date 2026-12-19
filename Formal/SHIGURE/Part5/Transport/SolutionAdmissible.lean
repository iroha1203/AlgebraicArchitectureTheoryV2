import Formal.SHIGURE.Part5.Transport.SolutionRules
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsRestriction

/-!
# 設定14.9　生記録から許容記録への制限

## Implementation notes

関係式を使うのは候補の比較を商に降ろす箇所である。
すべての許容記録には独立の条件を適用し、その充満部分圏で
第4部の制限の同値判定を使う。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution

variable {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] [Groupoid.{w} (R'.Data S.outputType)]
    {W : Witness S} {H : Rules.{u,v,w,z} R W} {H' : Rules.{u,v,w,z} R' W}
    (r : Reading H H')

namespace Reading

/-- 記録全体の間の関手。 -/
abbrev raw := r.comparisons.raw

/-- 任意の型で候補の値が輸送される。 -/
theorem candidate {i : S.TypeName} (x : RuleCandidate R i) :
    (r.θ.candidate x).eval = r.θ.onData i x.eval := r.θ.eval_candidate x

/-- 比較の関係を課した後の構文にも作用する。 -/
def onSyntax : SyntaxGroupoid H.syntaxData ⥤ SyntaxGroupoid H'.syntaxData :=
  syntaxTransport _ _ r.generators r.relations

/-- 比較生成元の意味の可換性を任意の比較語に延長する。 -/
theorem comparison_word {x y : FreeRuleGroupoid H.syntaxData.graph} (f : x ⟶ y) :
    r.raw.map (H.syntaxData.graph.freeEvaluation.map f) ≫
        eqToHom (r.candidate y.as.candidate).symm =
      eqToHom (r.candidate x.as.candidate).symm ≫
        H'.syntaxData.graph.freeEvaluation.map (r.generators.freeFunctor.map f) :=
  freeEvaluation_transport r.generators r.raw (fun _ => rfl) r.sound f

/-- 独立な許容条件での制限。 -/
def admitted : AdmissibleGroupoid R H.Q ⥤ AdmissibleGroupoid R' H'.Q :=
  admissibleTransport _ _ r.raw (fun _ hx => r.preserves S.outputType hx)

/-- 制限後の記録の像。 -/
theorem admitted_obj (x : AdmissibleGroupoid R H.Q) :
    (r.admitted.obj x).obj = r.θ.onData S.outputType x.obj := rfl

/-- 許容記録間の比較にも同じ作用を使う。 -/
theorem admitted_map {x y : AdmissibleGroupoid R H.Q} (f : x ⟶ y) :
    (r.admitted.map f).hom = r.comparisons.send f.hom := rfl

/-- 定理14.10 の第一段階。許容条件の反映と目標での比較不変性を使う。 -/
theorem admitted_equivalence [r.raw.IsEquivalence]
    (reflect : ∀ x, r.θ.onData S.outputType x ∈ H'.Q S.outputType → x ∈ H.Q S.outputType) :
    r.admitted.IsEquivalence :=
  TensorLaws.restrict_isEquivalence r.raw (H.Q S.outputType) (H'.Q S.outputType)
    (fun x => ⟨fun hx => r.preserves _ hx,reflect x⟩)
    (fun e => (H'.invariant e.hom).mp)

end Reading
end SHIGURE.Transport.Solution
